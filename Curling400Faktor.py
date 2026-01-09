#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
This experiment was created using PsychoPy3 Experiment Builder (v3.0.0b13),
    on Januar 31, 2019, at 13:37
If you publish work using this script please cite the PsychoPy publications:
    Peirce, JW (2007) PsychoPy - Psychophysics software in Python.
        Journal of Neuroscience Methods, 162(1-2), 8-13.
    Peirce, JW (2009) Generating stimuli for neuroscience using PsychoPy.
        Frontiers in Neuroinformatics, 2:10. doi: 10.3389/neuro.11.010.2008
"""
from __future__ import absolute_import, division
from psychopy import locale_setup, sound, gui, visual, core, data, event, logging, clock
from psychopy.constants import (NOT_STARTED, STARTED, PLAYING, PAUSED,
                                STOPPED, FINISHED, PRESSED, RELEASED, FOREVER)
import numpy as np  # whole numpy lib is available, prepend 'np.'
from numpy import (sin, cos, tan, log, log10, pi, average,
                sqrt, std, deg2rad, rad2deg, linspace, asarray)
from numpy.random import random, randint, normal, shuffle
import os  # handy system and path functions
import sys  # to get file system encoding
import pickle
import pandas as pd
import random
import copy
import socket
import xmlrpc.client
import socketserver
import threading
import struct
import time
import inspect
import sys
import os 
import sys
import matplotlib.pyplot as plt
import scipy.spatial as spatial



#!/usr/bin/env python
# encoding: utf-8

"""
biopacndt.py

Implementation of the biopacndt Python module with supporting classes
and functions for simplifying controlling remote AcqKnowledge instances
and process binary data sent by AcqKnowledge to Python code over network 
connections during data acquisitions.

Copyright (c) 2009-2010 BIOPAC Systems, Inc. All rights reserved.
"""

import socket
import xmlrpc.client
import socketserver
import threading
import struct
import time
import inspect
import sys
import os 

class AcqNdtChannel:
    """ AcqKnowledge Network Data Transfer Channel
    
    Stores information about a data channel within the active graph within
    AcqKnowledge.  This describes the hardware configuration, the settings
    that will be applied when data is acquired.   It also indicates if
    the channel is enabled for binary streaming or 
    
    This class should not be created or manipulated directly.
    
    AcqNdtServer returns AcqNdtChannel and populates the information. 
    """

    def __init__(self):
        """ Default constructor
        """
        
        ## Lists the channel type.  One of the following strings:
        ##
        ## "analog"     for physical analog channels of the MP device
        ## "digital"            for TTL digital input lines of the MP device
        ## "calc"       for calculation channels showing derived data
        ## "FaceReader"     for FaceReader channels showing emotional states
        ##                      received from FaceReader
        self.Type = None
        
        ## Index of the channel.  Each individual channel type has an
        ## index starting at 0.
        self.Index = None
        
        ## Number of bytes occupied by a single sample of binary data
        ## delivered over a network connection.
        ##
        ## For this release of the module, this will always be a fixed
        ## value of 8 bytes for all channels.
        self.DataSize = None
        
        ## Downsampling divider for the channel.  The hardware
        ## acquisition sampling rate may be divided by this value to
        ## obtain the channel sampling rate.  A value of 1 indicates
        ## the channel is not downsampled and is acquired "full speed".
        ##
        ## Data is delivered over network connections using the channel
        ## sampling rate.  If varying channel sampling rates are used,
        ## it is recommended to use the "multiple" communication mode
        ## to avoid the need to process frames.
        self.SamplingDivider = None
        
        ## Scaling factor for converting channel data.  This is used
        ## primarily to convert integer formatted data into actual
        ## amplitude data using the formula:
        ##
        ## v * Scale + Offset
        ##
        ## For this release of the module, this will always be a fixed
        ## value of 1.0 for all channels.  This may change in future
        ## module revisions.
        self.Scale = None
        
        ## Offset factor for converting channel data.  This is used
        ## primarily to convert integer formatted data into actual
        ## amplitude data using the formula:
        ##
        ## v * Scale + Offset
        ##
        ## For this release of the module, this will always be a fixed
        ## value of 0.0 for all channels.  This may change in future
        ## module revisions.
        self.Offset = None
        
        ## Boolean value indicating if AcqKnowledge will stream the
        ## data of this channel over a network connection during
        ## acquisition.
        ##
        ## This must be True for every channel used to construct
        ## an AcqNdtDataServer.
        ##
        ## If this is False, the channel may only be used for 
        ## "getMostRecentSampleValue" style XML-RPC calls.  Binary
        ## data will not be streamed to the client application.
        self.EnabledForDelivery = None
                    
    def GetSimpleChannelStruct(self):
        """ Converts the instance into a simple channel index structure.
        
        This simple structure may be used with XML-RPC control connection calls with an AcqNdtServer instance, such as getMostRecentSampleValue.
                
        Returns a dictionary containing the channel type and index
        """
        return {"type":self.Type,"index":self.Index}
        
    def __str__(self):
        """ Return printable string representation. """
        return "%s" % self.__dict__
    
    def __repr__(self):
        """ Return printable string representation. """
        return self.__str__()
    
    def __setattr__(self, name, value):
        """ Used to enforce attributes that are read-only and may be set only once.
        
        Only AcqNdtServer instances should return instances of these objects.
        Any of the properties of a channel cannot be changed in local
        objects, but rather must be configured through control connection
        XML-RPC calls.  This is why these attributes are read-only.
        """
        
        if (name not in self.__dict__) or (self.__dict__[name] is None):
            self.__dict__[name]=value
        else:
            if name == 'EnabledForDelivery':
                # We will allow only our specific AcqNdtServer Deliver function which
                # toggles channel delivery to modify this attribute since
                # it will explicitly sync it with the remote AcqKnowledge
                # application over the control connection.  All other callers
                # will be denied modification privileges.
                #
                # This of course isn't perfect, but is close enough to
                # remind callers of object immutability while adding a
                # 'friend' class.
                
                if sys._getframe(1).f_code.co_name == 'Deliver':
                    self.__dict__[name]=value
                else:
                    raise ACQException("AcqNdtChannel instances cannot be modified!")
                
            else:
                raise ACQException("AcqNdtChannel instances cannot be modified!")
        

class AcqNdtServer:
    """ Used to control a remote AcqKnowledge application.
    
    This class is used to perform common operations such as sending a
    graph template to AcqKnowledge, specifying which channels of an
    open graph should be delivered to an AcqNdtDataServer, starting
    data acquisitions, and waiting for the data acquisitions to end.
    
    This primarily is used to send configuration information and
    commands to AcqKnowledge.
    
    Attributes and member functions starting with Capital Letters
    are helper functions defined in this module.
    
    Invoking a member function with a lowercase letter will actually
    forward the function call to the control connection of the remote
    AcqKnowledge application.  See the "Control Connections" section of
    the "Network Data Transfer Reference" for descriptions of all of
    these available functions.  These control connection XML-RPC 
    functions may be invoked by their "Method name" as described in the
    documentation, removing the "acq." prefix.  For example, to invoke
    the "acq.toggleAcquisition()" XML-RPC method, you would use
    "AcqNdtServer.toggleAcquisition()" in Python code.
    
    This is meant to be used in conjunction with an instance of the
    AcqNdtDataServer object, which actually receives the data from
    AcqKnowledge.
    
    Internally, these classes use the network data transfer TCP transfer
    protocol with 2 second timeouts and native endian double valued
    channel data delivery.  Code using this class should not modfiy
    any of these transfer settings.
    """
    
    def __init__(self, host, port):
        """ Constructs an AcqKnowledge Data Transfer server.
        
        Internally, this uses the network data transfer's TCP transfer
        protocol with a timeout of 2 seconds.  These settings should
        
        host: The IP address or host name of a computer running AcqKnowledge.
        port: The port number where the XML-RPC server is listening on, either
              the value of "Control TCP Port" in AcqKnowledge's Networking
              preferences, or the port number as returned from an auto-discovery
              request.
        """
        
        self.__Host = str(host)
        self.__ControlPort = int(port)
        
        # Configure the list of remote procedure calls available on the
        # remote AcqKnowledge server control connection.  By querying
        # AcqKnowledge for the list of functions it supports, we don't
        # need to rewrite this Python module to support calls added
        # in newer versions of the NDT protocol.
        
        self.__rpcServerURL = "http://%s:%s/RPC2" % (self.__Host, self.__ControlPort)
        
        self.__RPC =  xmlrpc.client.ServerProxy(self.__rpcServerURL)
        
        # we will strip off the leading prefix from all of the XML-RPC method
        # names so we can access them directly as member functions in the
        # AcqNdtServer class.
        self.__acqRPCNamespace = "acq."
        fullList = self.__RPC.system.listMethods()
        #searches the full list of methods, if it starts with the acq namespace remove the acq prefix and add it to the list
        self.__rpcMethods = [m.replace(self.__acqRPCNamespace,"",1) for m in fullList if m.startswith(self.__acqRPCNamespace)]
        
        # Configure our fundamental binary data transfer type.  For ease
        # of moving data into Python, we will always use TCP connections
        # with double precision floating point delivery.
        #
        # Set the tcp mode here;  data type options will be set when the
        # array of available channels is retrieved.
        
        #always use tcp
        self.changeTransportType('tcp')
        #tcp timeout
        self.setDataConnectionTimeoutSec(2)
    
    def LoadTemplate(self, filename):
        """ Sends a graph template file to AcqKnowledge to create a new graph window with its hardware settings.
        
        filename: path to the graph template file on disk that should be transferred to AcqKnowledge 

        CAUTION:  Always remember to use the capitalized "LoadTemplate"!
        The lowercase XML-RPC control connection loadTemplate() function does
        not work with files on disk, only base64 encoded data.  This
        helper function will work directly with files on disk.
        
        CAUTION:  If the file specified is not an AcqKnowledge graph template
        file, sending it may crash AcqKnowledge.
        
        """
        
        # specify "rb" for cross platform  (http://bugs.python.org/issue1735418)
        fd = open(filename, "rb")
        
        # read arbitrary size file
        data = ""
        while True:
            partial = fd.read(1024)
            data += partial
            
            if "" == partial:
                break
                
        fd.close()
        
        binaryFile = xmlrpc.client.Binary(data)
        
        self.loadTemplate(binaryFile)
        
        # Note that after we load a new graph template file, the graph
        # template itself may contain previously saved network settings.
        # Network settings are stored and saved within graph files.
        #
        # Since our Python data server does require TCP connections and
        # we want to keep data connections open temporarily after the
        # completion of the acquisition to deliver the final data samples,
        # we will always reset the transfer mode and timeout after we
        # load the settings from a new graph template within AcqKnowledge.
        
        #always use tcp
        self.changeTransportType('tcp')
        #tcp timeout
        self.setDataConnectionTimeoutSec(2)

    
    def GetChannels(self, channelType):
        """ Get a list of channels of a specific type set for data acquisition in the front most graph in AcqKnowledge.
        
        Each type of data channel should be retrieved with individual calls
        to this function.  After LoadTemplate() is used, this function should
        be called again to retrieve the new settings and perform background
        initializations needed to use AcqNdtDataServer objects to receive
        their data over the network.
    
        channelType: "analog", "digital", "calc", or "FaceReader
        
        Returns a list of AcqNdtChannel objects describing all channels of the specified type.
        
        To be compatible with the AcqNdtDataServer class, this will configure
        all of the channels to be transferred to our Python code using double
        precision floating point native endian format.  Code using 
        AcqNdtDataServer should *not* change the data type!
        
        """
        
        aChannels = []
        enabledCH = self.getEnabledChannels(channelType)
        
        for index in enabledCH:
            aCH = AcqNdtChannel()
            aCH.Type = channelType
            aCH.Index = index
        
            aCH.SamplingDivider = self.getDownsamplingDivider(aCH.GetSimpleChannelStruct())
            
            #for simplicity only handle 64 bits native endian channels
            dataTypeStruct = {"type":"double","endian":sys.byteorder};
            self.changeDataType(aCH.GetSimpleChannelStruct(), dataTypeStruct)
            aCH.DataSize = 8 #data type size in bytes 64 bits
            aCH.Scale = 1.0
            aCH.Offset = 0.0
            
            aCH.EnabledForDelivery = self.getDataDeliveryEnabled(aCH.GetSimpleChannelStruct())
            aChannels.append(aCH)
        
        return aChannels
    
    def GetAllChannels(self):
        """Get a list of all of the data channels enabled for acquisition in the front most graph in AcqKnowledge.
        
        After LoadTemplate() is used, this function should
        be called again to retrieve the new settings and perform background
        initializations needed to use AcqNdtDataServer objects to receive
        their data over the network.
            
        Returns a list of AcqNdtChannel objects describing all channels of the specified type.
        
        To be compatible with the AcqNdtDataServer class, this will configure
        all of the channels to be transferred to our Python code using double
        precision floating point native endian format.  Code using 
        AcqNdtDataServer should *not* change the data type!
        """
        
        return self.GetChannels('analog') + self.GetChannels('digital') + self.GetChannels('calc') + self.GetChannels('FaceReader')
    
    def GetChannelLabel(self, acqChannel):
        """Get the label for a specified channel
        
        acqChannel:  must be of type biopacndt.AcqNdtChannel
        """
        
        return self.getChannelLabel(acqChannel.GetSimpleChannelStruct())
    
    def GetDataConnectionPort(self, acqChannel):
        """Get the data connection port for the specified channel.
        
        When multiple TCP connection delivery is being used, this port number
        should be used in the constructor to create an AcqNdtDataServer
        for receiving the data of the channel during acquisitions.
        Use the call:
        
            o.changeDataConnectionMethod('multiple')
        
        to ensure multiple TCP connection protocol for use with per-channel
        ports (where o is an instance of AcqNdtServer).
        
        acqChannel: must be of type biopacndt.AcqNdtChannel
        """
        return self.getDataConnectionPort(acqChannel.GetSimpleChannelStruct())
        
    def ChangeDataConnectionPort(self, acqChannel, port):
        """Changes the data connection port for the specified channel.
        
        When multiple TCP connection delivery is being used, this port number
        should be used in the constructor to create an AcqNdtDataServer
        for receiving the data of the channel during acquisitions.
        Use the call:
        
            o.changeDataConnectionMethod('multiple')
        
        to ensure multiple TCP connection protocol for use with per-channel
        ports (where o is an instance of AcqNdtServer).
        
        acqChannel: the channel. it must be of type biopacndt.AcqNdtChannel
        port: a valid TCP port.  Note that this port must not be in use by
              any other channels or applications.  In general, security
              restrictions prevent most user accounts from using ports
              underneath 1024.
        """
        return self.changeDataConnectionPort(acqChannel.GetSimpleChannelStruct(), port)
        
    def DeliverAllEnabledChannels(self):
        """Sets all the channels that are enabled for acquisition to be delivered via the Network Data Transfer protocol.
        
        After enabling all channels, code should then construct an appropriate
        AcqNdtDataServer instance, either a single instance for 'single'
        data delivery or one instance for each channel for 'multiple' 
        connection data delivery.
        
        Returns a list of all of the AcqNdtChannel objects enabled for data
        delivery.
        """
        for c in self.GetAllChannels():
            self.Deliver(c, True)
            
        return self.GetAllChannels()
        
    def Deliver(self, acqChannel, state):
        """Change whether the data of a specific channel will be delivered by AcqKnowledge to an AcqNdtDataServer.
        
        Not all channels that are acquired necessarily need to be streamed
        by AcqKnowledge.  For example, if an analog channel is used only as 
        a source for a calculation channel and the Python code examines only
        the calculation channel data, turning off the analog channel for
        network data delivery will reduce network and CPU load to allow
        AcqKnowledge to work more efficiently.
        
        If in 'single' connection mode, channels that have their 
        EnabledForDelivery attribute equal to False will not be included in
        each data frame.
        
        If in 'multiple' connection mode, channels that have their 
        EnabledForDelivery attribute equal to False will not have any
        connectinos made to AcqNdtDataServers listening on that channel's
        port.
        
        """
        
        self.changeDataDeliveryEnabled(acqChannel.GetSimpleChannelStruct(), state)
        acqChannel.EnabledForDelivery = state
        
    def WaitForAcquisitionEnd(self):
        """Blocks until any data acquisition within AcqKnowledge has completed.
        
        While blocked, all AcqNdtDataServer instances and registered data
        handlers will continue to process data.  Additionally any other
        preemptive threads will continue to run.
        
        Use this instead of writing custom loops calling getAcquisitionInProgress().
        This helper method helps reduce control thread network requests which
        helps AcqKnowledge and network data delivery to function more efficiently.
        """
        
        while self.getAcquisitionInProgress():
            time.sleep(0.25)
        
        # sleep for an additional 1.5 second here.  when the data acquisition
        # ends within AcqKnowledge, the final samples of data from the
        # acquisition will still be transferred after the acquisition has
        # halted (due to our 'connection timeout' of 2 sec.).
        #
        # by waiting for an additional period, we'll hopefully be able to 
        # catch and process the final bits of data coming in over the
        # network connection.  This will hopefully prevent the majority of
        # cases where Python code using this module starts invoking cleanup
        # functions before all of the data has actually been received.
        
        time.sleep(1.5)
            
    def DispatchedMethodList(self):
        """Returns a list of all available control channel methods.
        
        These methods are documented in the "Control Connections" section 
        of the Network Data Transfer Reference.
        """
        
        return self.__rpcMethods 
    
    #dispatched functions
    def __getattr__(self, item):
        """Redirects undefine attributes to the RPC call.
        
        Used to invoke remote functions for the connected AcqKnowledge 
        application as native python instance methods.
        """

        # all redirect methods that are actually an rpc method
        if item not in self.__rpcMethods:
            raise AttributeError(item)
            
        try:
            rpc_name = self.__acqRPCNamespace + item
            return self.__RPC.__getattr__(rpc_name)
        except:
            raise AttributeError(item)

            
class AcqNdtChannelRecorder:
    """Helper class that may be used with an AcqNdtDataServer to stream received channel data into a binary file on disk.
    
    This class keeps additional parameters for the data server callback
    to locate the file on disk and to match specific channels of each frame.
    
    Data will be written to disk in 64 bit native endian double format.
    """
    
    def __init__(self, filename, channel):
        """Default constructor.
        
        filename:   absolute path to the file on disk where binary data should
                    be kept.  Previous file contents will be overwritten.
        channel:    AcqNdtChannel object of the channel whose data should be
                    recorded.
        """
        
        self.__binFile = open(filename, "wb")
        self.__channel = channel
    
    def __del__(self):
        """Default destructor.
        
        Closes any open filehandles which will no longer be referenced after
        this object no longer exists.
        """
        
        if self.__binFile and not self.__binFile.closed:
            self.__binFile.close()

    def Close(self):
        """Write any remaining data to the file and close open filehadles.
        """
        self.__binFile.flush()
        self.__binFile.close()

    def Write(self, index, frame, channelsInSlice):
        """Callback function to handle data as delivered from an AcqNdtDataServer.  Writes data to the file on disk.
        
        index:  hardware sample index of the frame passed to the callback.
                to convert to channel samples, divide by __channel.SamplingDivider
        frame:  a tuple of doubles representing the amplitude of each channel
                at the hardware sample position in index.  The index of the
                amplitude in this tuple matches the index of the corresponding
                AcqNdtChannel structure in channelsInSlice
        channelsInSlice:    a tuple of AcqNdtChannel objects indicating which
                channels were acquired in this frame of data.  The amplitude
                of the sample of the channel is at the corresponding location
                in the frame tuple.
        """
        
        # if our file has already been closed by a call to Close(), no
        # need to perform any processing
        
        if self.__binFile.closed:
            return
        
        # locate the index into the frame that has the amplitude for our
        # specific channel
        
        frameIndex = 0
        for ch in channelsInSlice:
            if self.__channel.Type != ch.Type and self.__channel.Index != ch.Index:
                frameIndex += 1
            else:
                break

        if frameIndex == len(frame):
            # our channel was not present in the frame.  This is expected if
            # our channel is downsampled and may not have a valid amplitude at
            # each hardware sample index position.
            
            return

        # put call for data storing into Try/Except bracket to hide any possible run-time exception
        try:
            self.__binFile.write(struct.pack("d",frame[frameIndex]))
        except:
            pass

            
class AcqNdtDataServer(socketserver.ThreadingMixIn, socketserver.TCPServer):
    """Receives binary data from AcqKnowledge during acquisitions using the network data transfer protocol and invokes callbacks to allow clients to process the data.
    
    Prior to starting the acquisition, the AcqNdtDataServer objects must be
    created, callbacks registered using RegisterCallback(), and Start() invoked.
    
    If the delivery method used by the AcqNdtServer is 'single', then only
    one AcqNdtDataServer object should be used.  If the delivery method used
    by the AcqNdtServer is 'multiple', then there should be one AcqNdtDataServer
    object created for each channel of data being received.
    
    After the acquisition is finished, Stop() should be invoked for each
    AcqNdtDataServer to clean up processing and release network resources
    used only during the acquisition.
    """
    
    def __init__(self, port, channels):
        """Default constructor.
        
        The arguments supplied to the constructor should vary depending on
        the transfer mode of the AcqNdtServer object.
        
        
        If AcqNdtServer.getDataConnectionMethod()=='single'
        
        port:   set this paramter to AcqNdtServer.getSingleConnectionModePort()
        channels:   set this paramter to a list of all of the AcqNdtChannel objects
                    that are set for delivery.  This list may be determined by the
                    following list comprehension:
                    
                    [x for x in AcqNdtServer.GetAllChannels() if x.EnabledForDelivery]
        
        
        If AcqNdtServer.getDataConnection()=='multiple', construct one object
        for a specific AcqNdtChannel c using:
        
        port:   set this paramter to AcqNdtServer.GetDataConneciton(c)
        channels:   set this parameter to a single element list with the channel object, e.g.
        
                    [c]
        """
        
        self.__enabledChannels = channels
        
        self.__callBacks = {}
        self.__closedCallBacks = {}
        self.__collect = True
        
        self.__collectorThread = threading.Thread(target=self.handle_request)
        self.__collectorThread.setDaemon(True)
        
        socketserver.TCPServer.__init__(self, ("",port), self.AcqNdtDataHandler)
        # configure the socket for re-use 
        self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    
    def __del__(self):
        """Default destrutor.
        
        Make sure that if our socket has not been closed, we perform appropriate
        cleanup to close the socket.
        """
        
        try:
            self.server_close()
        except:
            pass
    
    def RegisterCallback(self, name, callback):
        """Register a new callback function to be invoked to process data as it is delivered from AcqKnowledge.
        
        name:       set to a unique identifier that may reference the callback in RemoveCallback
        callback:   set to the function callback.  Callbacks are invoked with
                    three parameters and should have a signature
                    "f(hardwareIndex, frame, chanInfo)".  These parameters
                    are interpreted as follows:
                    
                    hardwareIndex   the sample position of data that was acquired
                                    as measured at the acquisition sampling rate.
                                    For channels that are downsampled, this
                                    should be divided by the SamplingDivider to
                                    convert to a channel-relative sample.
                    
                    frame           a tuple of amplitude values for channels as
                                    sampled at this hardware index
                    
                    channelInfo     a tuple of AcqNdtChannel objects with the
                                    information corresponding to amplitude at
                                    the same position within the frame tuple.
                                    These may be used to determine channel type,
                                    index, dividers, etc.  They will always
                                    be elements of the channels array passed
                                    into the constructor.
        """
        
        if name in self.__callBacks:
            raise ACQException("Callback name '" + name + "' is already in use")
        
        self.__callBacks[name] = callback
    
    def RemoveCallback(self, name):
        """Remove a previously registered callback.
        
        name:   unique ID of the callback to be registered.
        """
        
        if name in self.__callBacks:
            del self.__callBacks[name]
        
    def GetCallbacks(self):
        """Returns a dictionary of all registered callbacks, key is unique ID name, value is function reference.
        """
        
        return dict(self.__callBacks) # read only
            
    def RegisterCloseCallback(self, name, callback):
        """Register a new callback function to be invoked when the socket is closed..
        
        name:       set to a unique identifier that may reference the callback in RemoveCallback
        callback:   set to the function callback.  Callbacks are invoked with
                    no parameters and should have a signature
                    "f()".
        """
        
        if name in self.__closedCallBacks:
            raise ACQException("Close callback name '" + name + "' is already in use")
        
        self.__closedCallBacks[name] = callback
    
    def GetCloseCallbacks(self):
        """Returns a dictionary of all registered close callbacks, key is unique ID name, value is function reference.
        """
        
        return dict(self.__closedCallBacks) # read only
    
    def IsCollecting(self):
        """Returns whether this object is actively waiting to process incoming network data.
        """
        return self.__collect
    
    def SetCollecting(self, state):
        """Change whether the object should continue processing incoming network data.
        
        Should only be used by the data handling implementation.
        
        state:  New collecting state, True or False
        """
        self.__collect = state
        
    def GetEnabledChannels(self):
        """Return a list of AcqNdtChannel objects whose incoming data is processed by this object.
        """
        return self.__enabledChannels
    
    def Start(self):
        """Begin waiting to receive data from AcqKnowledge and processing incoming data.
        
        This should be called prior to starting the data acquisition within AcqKnowledge.
        """
        self.__collect = True
        self.__collectorThread.start()
        
    def Stop(self):
        """Stop processing incoming data.
        
        This should be called after data acquisition within AcqKnowledge has halted.
        """
        self.__collect = False
        self.__collectorThread.join()
        
        # after our collection thread has stopped, also close our server socket.
        # this avoids leaving it bound after the object is finished being
        # used.
        
        try:
            self.socket.shutdown(socket.SHUT_RDWR)
        except:
            pass
        
        try:
            self.server_close()
        except:
            pass
        
    class AcqNdtDataHandler(socketserver.BaseRequestHandler):
        """Internal implementation class used to handle the incoming data connections.
        
        Should not be used outside of the biopacndt module.
        """
        
        def handle(self):
            """Handle incoming data connection request.
            
            When the appropriate incoming data connection is made, it begins continuously
            reading in the binary data delivered over the connection (assumed 64 bit
            floating point native endian) and invokes registered data handling callbacks
            to allow client code to process the data appropraitely.
            """
            
            enabledChannels = self.server.GetEnabledChannels()
            
            # check if the channels were porperly set
            if len(enabledChannels) == 0:
                self.server.SetCollecting(False)
    
            # use python long to avoid wrap issues.  Long is fine here
            # as it matches the 32 bit maximum limit on hardware samples
            # within AcqKnowledge.
            index = 0
            while self.server.IsCollecting():
                # determine how many bytes to read per frame
                binaryFormat = ""
                channelsInSlice = []
                if len(enabledChannels) == 1:
                    channelsInSlice = enabledChannels
                else:
                    for ch in enabledChannels:
                        if ((index % ch.SamplingDivider) == 0):
                            channelsInSlice.append(ch)
    
                binaryFormat = "d"*len(channelsInSlice)
    
                # number of bytes to read #move the comment somewhere else
                recvLen = len(binaryFormat)*8 #assumes 64-bit double
    
                # ignore request for zero bytes
                if 0 != recvLen:
                    # read the bytes off the socket
                    buf = self.request.recv(recvLen)
                    
                    # stop error
                    if len(buf) != recvLen:
                        # invoke the close handlers if AcqKnowledge diconnected
                        if len(buf) == 0:
                            closeCallbacks = self.server.GetCloseCallbacks()
                            for (name, func) in closeCallbacks.items():
                                func()
                        
                        self.server.SetCollecting(False)
                    else:
                        # convert the buffer into an array of doubles
                        frame = struct.unpack(binaryFormat, buf)
                        
                        # convert the modifiable list of channel info into
                        # a tuple to prevent modfiication by callbacks
                        
                        channelsInSliceTuple = tuple(channelsInSlice)
                        
                        # call the callback functions
                        callbacks = self.server.GetCallbacks()
                        for (name, func) in callbacks.items():
                            func(index, frame, channelsInSliceTuple)
                
                index += 1

class ACQException(Exception):
    """Exceptions thrown for various error conditions in the classes contained
    in this module.
    """
    
    def __init__(self, message):
        """Default constructor.
        
        message:    text indicating the error condition leading to the exception.
        """
        Exception.__init__(self, message)
    
def AcqNdtQuickConnect():
    """Helper function for quickly obtaining a server object for a running AcqKnowledge instance.
    
    This will return an AcqNdtServer object either for the localhost computer or,
    if AcqKnowledge is not running on the local computer, the first comptuer
    found on the network where AcqKnowledge is running with networking functionality
    enabled.
    
    If you want to connect to a specific machine by IP address, construct
    the AcqNdtServer object manually instead.
    """
    
    serverList = FindAcqNdtServers()
    
    if len(serverList) < 1:
        raise ACQException("No AcqKnowledge Servers Found")
    
    hostname, port = serverList[0]
    
    return AcqNdtServer(hostname, port)

def FindAcqNdtServers():
    """Locates any comptuers on the network where AcqKnowledge is running with
    the networking feature enabled and with the "Respond to auto-discovery requests"
    Networking preference enabled.
    
    return:  list of tuples, one tuple for each located server.  first tuple 
             element is an IPV4 address, second tuple element is the 'control
             conection port' that should be passed to the AcqNdtServer constructor.
    
    If AcqKnowledge is running on the current machine, the current machine
    information will always be returned as the first tuple in the list.
    
    If auto-discovery is disabled within the Networking preferences, this
    function will not be able to find that specific computer and its IP address
    and control port information will need to be hardcoded to connect to it
    with the AcqNdtServer constructor.
    """
    
    # assemble and send out our broadcast packet to contact any running
    # AcqKnowledge applications.
    
    sendPort = 15012
    sendMsg = "AcqP Client"
    hostPort = ('255.255.255.255', sendPort)
    
    finderSock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    finderSock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
    finderSock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    finderSock.settimeout(0.25) # only wait a quarter second for responses
    
    sendMsgBytes = str.encode(sendMsg) #required as of Python 3.5
    
    messagePrefix = "AcqP Server Port"
    finderSock.sendto(sendMsgBytes, hostPort)
    
    # loop for the timeout period specified above to receive responses
    # from as many AcqKnowledge instances as possible.
    
    acqServerPort = []
    try:
        while True:
            (recvMsg, (ipAddr,port)) = finderSock.recvfrom(512)
            recvMsg = recvMsg.decode()#required as of Python 3.5
            if recvMsg.startswith(messagePrefix):
                tokens = recvMsg.split(":")
                if len(tokens) == 2:
                    # make sure our IP address does not already appear in the list
                    
                    for x in acqServerPort:
                        if x[0] == ipAddr:
                            break
                    else:
                        # we didn't find it in any of our tuples, so add it to the list
                        acqServerPort.append( (ipAddr, tokens[1]) )
    except socket.timeout:
        pass #  we just timed out
    
    # networks may contain multiple computers running AcqKnowledge
    # that can respond to this request.  A common scenario is to
    # run applications on the same computer as AcqKnowledge.  To
    # facilitate this, if the localhost responded we will move it
    # to the front of the list.  This will allow the first element
    # to always be used to refer either to the current computer 
    # otherwise the first available computer.
    
    try:
        # we will search only for IPv4 addresses as our socket code is
        # not IPv6 compatible
        myIP = [x for x in ( socket.getaddrinfo(socket.gethostname(), None) ) if x[0] == socket.AF_INET][0][4][0]
    except socket.gaierror:
        myIP = None
    except IndexError:
        myIP = None
        
    for i in range(len(acqServerPort)):
        ipAddr, port = acqServerPort[i]
        if (ipAddr == '127.0.0.1') or ( myIP and ( ipAddr == myIP ) ):
            acqServerPort[i], acqServerPort[0] = acqServerPort[0], acqServerPort[i]
            break
    
    return acqServerPort

def main():
    """Basic self test code to connect to the first located AcqKnowledge
    server and print out its XML-RPC method list.
    """
    
    print("Self test start")
    print("Locating AcqKnowledge NDT Servers...")
    serverList = FindAcqNdtServers()
    
    if len(serverList) < 1:
        print("No AcqKnowledge Servers Found")
        return
    
    hostname, port = serverList[0]
    print("Connecting to %s at port %s" % serverList[0])
    acqServer = AcqNdtServer(hostname, port)
    methodList = acqServer.DispatchedMethodList()
    
    print("Dispatched Method List:")
    print("---")
    for method in methodList:
        print(method)
    print("---")
    
    print("Acq Server [%s:%s]" % (hostname, port))
    print("MP Device Type: %s" % acqServer.getMPUnitType())
    print("Self test complete.")

if __name__ == '__main__':
    main()


""" 1: establish Server connection
    2: read in list of active channels 
    3: for those Channels create channel objects
    4: read in the last provided sample for those channels
"""

"""
#1. Copy + Paste the whole biopacndt.py Code to establish all classes except for the last def(main) function

#2. define your Server
serverList = FindAcqNdtServers ()
hostname, port = serverList [0]
acqServer = AcqNdtServer (hostname, port) 

#3. create resource and template path 
resourcePath = os.getcwd() + os.sep + "resources"
templateName = resourcePath + os.sep + "sample.gtl"
#templateName = 'C:\\Users\\AG_Networkplasticity\\resources\\var-sample-no-base-rate.gtl'


#4.ask AcqKnowledge which TCP port number will be used when it tries
    #to establish its data connection     
#singleConnectPort = acqServer.getSingleConnectionModePort()

if acqServer.getDataConnectionMethod() != ("multiple"):
    acqServer.changeDataConnectionMethod("multiple")
    print ("Data Connection Method Changed to: multiple")

#5. get your active channels
enabledChannels = acqServer.DeliverAllEnabledChannels()
channel1 = enabledChannels [0]
channel2 = enabledChannels [1]


#7. define DataServer to record and get to the enabled Channels

dataServers = []
dataRecorders = []
for eCH in enabledChannels:
    # check which TCP port AcqKnowledge is using to send the data for
    # the channel       
    chPort = acqServer.GetDataConnectionPort(eCH)
    # construct the data server to receive the data for this channel    
    # from AcqKnowledge.  Note that the constructor takes a list of
    # channels, so we need to make a single-item list with the
    # channel object being received.
        
    channels = [eCH];
    dserver = AcqNdtDataServer(chPort, channels)
        
    # add the callback to print out the data for this channel to
    # the console.
    #
    # On Windows ActiveState Python exhibits dramatic inefficiencies
    # with using the print function, particularly in threaded
    # environments.  Using print for each sample is so inefficient      
    # that even a full minute of additional processing time is not
    # enough to allow all the different threads to handle the
    # incoming data!
    #
    # For Windows, we will not print the data to the Python
    # console. Instead, we will just write it to disk.
        
    if os.name != 'nt':
        dserver.RegisterCallback("OutputToScreen",multiConnectToScreen)
        
    # create an AcqNdtChannelRecorder object to save the data of this
    # channel on disk.  This will create the binary output file within      
    # the "resources" directory.
    #
    # The AcqNdtChannelRecorder takes a full absolute path to the destination
    # file and the AcqNdtChannel object of the channel being recorded.
        
    filename = "multi-%s-%s.bin" % (eCH.Type, eCH.Index)
    savepath = resourcePath + os.sep 
    fullpath = resourcePath + os.sep + filename
    recorder = AcqNdtChannelRecorder(fullpath, eCH)
        
    # add the callback for the channel recorder to the data server for
    # this channel to process the data as it is received and spool it
    # to disk
        
    dserver.RegisterCallback("BinaryWriter",recorder.Write)
        
    # track our allocated recorders for post-acquisition cleanup
        
    dataRecorders.append(recorder)
        
    # start the data server.  The data server will start listening for
    # AcqKnowledge to make the data connection for this channel and
    # start processing the channel's data.
    #
    # All AcqNdtDataServers must be started prior to initiating our
    # data acquisition.
    #
    # Note that each data server is running on its own independent
    # preemptive thread, so delivery and processing of the data
    # for each individual channel is not directly synchronized with
    # the ohters.  If sample-index multiple channel synchronization
    # is required, it will need to be implemented manually or,
    # alternatively, use the 'single' connection mode and break
    # apart each individual frame.
        
    dserver.Start()
        
    # track our allocated data servers for post-acquisition cleanup
        
    dataServers.append(dserver)

acqServer.toggleAcquisition()

    #x= RegisterCallback(self, name, callback)

    # wait for AcqKnowledge to finish acquiring all of the data in the graph.
    
acqServer.WaitForAcquisitionEnd()
        
    # give ourselves an additional 15 seconds to process any data that
    # may have been sent at the end of the acquisition or is waiting
    # in our data server queue.
        
time.sleep(5)
    
    # stop all of the channel data servers now that all of the transmitted
    # information has been processed
    
for ds in dataServers:
    ds.Stop()
        
    # stop the AcqNdtChannelRecorders.  This will flush the data for all of
    # the channels to disk and will close the files.
    
for dr in dataRecorders:
    dr.Close()

#dhandler = dserver.AcqNdtDataHandler (chPort, hostname, dserver)

#8.Register Callbacks and Start Data Acquisition with dataServer








### try to read bin file
import pandas as pd
import seaborn as sns 
from matplotlib import pyplot as plt
import numpy as np

savepath = "C:\\Users\\AG_Networkplasticity\\resources\\"
x_filename=savepath+"multi-analog-0.bin"
y_filename=savepath+"multi-analog-1.bin"

x=[]
y=[]
with open(x_filename, "rb") as f:
    byte=f.read(1)
    while byte:
        x.append(ord(byte))
        byte = f.read(1)
with open(y_filename, "rb") as f:
    byte=f.read(1)
    while byte:
        y.append(ord(byte))
        byte = f.read(1)

coord=list(zip(x,y))


#make array
array_coord = np.array (coord)
#make dataframe 
df_coord = pd.DataFrame (array_coord)
#rename dataframe to plot with sns
df_coord.rename (columns = {'0':'x','1':'y'}, inplace =True)
df_coord.keys

#plot with sns
sns.lineplot (data=df_coord, x= 'x',y='y')
sns.scatterplot (data=df_coord, x= 'x',y='y')
"""


# Ensure that relative paths start from the same directory as this script
_thisDir = "C:/Users/AGNetworkPlasticity/Desktop/Marian/JoystickTask/"
os.chdir(_thisDir)

path = "C:/Users/AGNetworkplasticity/Desktop/Marian/JoystickTask/"
    
    #from PIL import Image

    #black = Image.open ('black.png')
    #black.show ()


    #"powerpoint.exe /s <filename>.ppt"
    #os.system("powerpoint.exe black.ppt")
    #os.system('black.png')

    # Store info about the experiment session
psychopyVersion = '3.0.0b13'
expName = 'Curling_task'  # from the Builder filename that created this script
expInfo = {'Session': '', 'participant': '', 'Reinforcement': '', 'Rotation_angle': '', 'Hand': ''}
dlg = gui.DlgFromDict(dictionary=expInfo, title=expName)
if dlg.OK == False:
    core.quit()  # user pressed cancel
expInfo['date'] = data.getDateStr()  # add a simple timestamp
expInfo['expName'] = expName
expInfo['psychopyVersion'] = psychopyVersion

# Data file name stem = absolute path + name; later add .psyexp, .csv, .log, etc
filename = _thisDir + os.sep + u'data/%s_%s_%s' % (expInfo['participant'], expName, expInfo['date'])

# An ExperimentHandler isn't essential but helps with data saving
thisExp = data.ExperimentHandler(name=expName, version='',
    extraInfo=expInfo, runtimeInfo=None,
    originPath=path+'/Curling_task_lastrun.py',
    savePickle=True, saveWideText=True,
    dataFileName=filename)
# save a log file for detail verbose info
logFile = logging.LogFile(filename+'.log', level=logging.EXP)
logging.console.setLevel(logging.WARNING)  # this outputs to the screen, not a file

endExpNow = False  # flag for 'escape' or other condition => quit the exp

# Start Code - component code to be run before the window creation
from psychopy.hardware import joystick as joysticklib  # joystick/gamepad accsss
from psychopy.experiment.components.joystick import mouseJoystick as fakejoysticklib


### initialize AcqKnowledge
acqServer = AcqNdtQuickConnect()
if not acqServer:
    print ("No AcqKnowledge servers found!")
    sys.exit()

if acqServer.getAcquisitionInProgress ():
    acqServer.toggleAcquisition ()
    print ("Current data acquisition stopped")



resourcePath = os.getcwd () + os.sep + "resources"
templateName = resourcePath + os.sep + "analogplot.gtl"

if acqServer.getDataConnectionMethod() != "single":
    acqServer.changeDataConnectionMethod("single")
    print ("Data Connection Method Changed to: single")

channels = acqServer.DeliverAllEnabledChannels()
xchannel = [ channels[0] ]
ychannel = [ channels[1] ]
channelToRecord = channels

singleConnectPort = acqServer.getSingleConnectionModePort()
dataServer = AcqNdtDataServer(singleConnectPort,channels)


def feedTuple (index, frame, channelsInSlice):
    """Callback for use with an AcqNdtDataServer to display incoming channel data in the canvas.
        
    index:  hardware sample index of the frame passed to the callback.
                    to convert to channel samples, divide by the SampleDivider out
                    of the channel structure.
    frame:  a tuple of doubles representing the amplitude of each channel
                    at the hardware sample position in index.  The index of the
                    amplitude in this tuple matches the index of the corresponding
                    AcqNdtChannel structure in channelsInSlice
    channelsInSlice:        a tuple of AcqNdtChannel objects indicating which
                    channels were acquired in this frame of data.  The amplitude
                    of the sample of the channel is at the corresponding location
                    in the frame tuple.
    """
        
    # append the channel data to the end of our list of received data. 
    analog_x.append(frame[0])
    analog_y.append (frame[1]) 

dataServer.RegisterCallback("FeedTuple", feedTuple)
dataServer.Start ()
# Setup the Window
'''
win = visual.Window(
    size=(1366, 768), fullscr=True, screen=0,
    allowGUI=False, allowStencil=False,
    monitor='testMonitor', color=[0,0,0], colorSpace='rgb',
    blendMode='avg', useFBO=True)
'''
# define formula
def distance_to_line(center, target, point):
    '''
    enter center, target, and point as numpy arrays
    returns the perpendicular distance
    '''
    d=np.cross(target-center,point-center)/np.linalg.norm(target-center)
    return d


# this setting actually doesn't match the monitor size but helps to show stimuli without distortion (We need a square!!!)
win = visual.Window(
    size=(1080, 1080), fullscr=False, screen=0,
    allowGUI=False, allowStencil=False,
    monitor='testMonitor', color=[0,0,0], colorSpace='rgb',
    blendMode='avg', useFBO=True)
# store frame rate of monitor if we can measure it
expInfo['frameRate'] = win.getActualFrameRate()
if expInfo['frameRate'] != None:
    frameDur = 1.0 / round(expInfo['frameRate'])
else:
    frameDur = 1.0 / 60.0  # could not measure, so guess

# Initialize components for Routine "beginning_instruction"
beginning_instructionClock = core.Clock()
text = visual.TextStim(win=win, name='text',
    text=u'Bitte "schieße" den Cursor mit dem Joystick so genau wie m\xf6glich in die Mitte des roten Zielobjektes und gehe anschlie\xdfend zur\xfcck zur Mitte. Versuche eine m\xf6glichst kleine Bewegung zu machen.',
    font='Arial',
    pos=(0, 0), height=0.1, wrapWidth=None, ori=0, 
    color='white', colorSpace='rgb', opacity=1, 
    languageStyle='LTR',
    
    depth=0.0);

# Initialize components for Routine "break_instruction" 
break_instructionClock = core.Clock()
text_2 = visual.TextStim(win=win, name='text_2',
    text=u'Du kannst jetzt eine Pause machen. Um das Experiment fortzusetzen, dr\xfccke die Leertaste.',
    font='Arial',
    pos=(0, 0), height=0.1, wrapWidth=None, ori=0,
    color='white', colorSpace='rgb', opacity=1, 
    languageStyle='LTR',
    depth=0.0);

# Initialize components for Routine "sequence_trial"
sequence_trialClock = core.Clock()
performance_clock = core.Clock()

target_times_all=[] # times when targets were reached
target_times_joy_all=[]
reaction_times_all = []
reaction_times_joy_all = []
targets_reached=0
target_number=[] #definiert den targetindex (siehe targets) fürs zufallstarget
target_timecourse_all=[] # time series of targets
trial_success=[] # list indicating whether trials were successfull
joy_x=[]
joy_y=[]
joy_xscal = []
joy_yscal = []
x_all=[] # List containing all x_coordinates
y_all=[] # List containing all y_coordinates
ax_all = [] #List containing all analog_x_coordinates
ay_all = [] # List containing all analog_y_coordinates
xscal_all = [] #List containing all x_coordinates scaled 
yscal_all = [] #List containing all y_coordinates scaled
rotate_x_all=[] # List containing all x_coordinates
rotate_y_all=[] # List containing all y_coordinates
trialnum=0 # current trial-index
seq_id=[] # identifier of sequence type
reward_id=[] # identifier of reward type
rotation_id=[] # identifier of rotation type
rotation_angle=[]
seq_num=[] # identifies the number of the ongoing sequnece for each frame
sequence_length=1 # must be 8!rial!! set sequence length
trial_times=[]
trial_times_joy=[]
reward_success=[]
trial_bank_status=[]
trial_median=[]
repeated_sequence_list=[] # a list of the lists of targets reached in a reproduce trial
sequence_times=[]
sequence_times_all=[]
all_coordinates=[]
distances_all=[]
distance_sum_all = []
angle_all = []
reward_amount_per_trial_list = []
analog_x= []
analog_y= []
center_all=[]
euc_distances_all = []
reward_bank_list = []


# target coordinates 
targets=[(-0.6,-0.15), (0.6,-0.15)] # durch diese Koordinaten erreichen wir 15° Rotation in der Baseline für die Mitte (ohne adaptation)

# Define sequences in target order: random: seqid=0; Sequence A: seq-id=1; Sequence B: seq_id=2
target_order=['random',[0],[1]]
seq_label=['Random', 'A', 'B']
reward_label=['Neutral','Gain', 'Loss']


if int(expInfo['Hand'])==0: # right hand used for joystick movement
    trialorder_learn=[np.zeros(400)+1]
    #randomly shuffle target position lists 
    pos_target_outside = targets[0] #muss raus    liste 1 50*050*1 randomisiert usw. concatenate alle 3 Listen
elif int(expInfo['Hand'])==1: # left hand used for joystick movement
    trialorder_learn=[np.zeros(400)+2]
    pos_target_outside = targets[1]
trialorder_learn=np.concatenate(trialorder_learn)
#trialorder_test=[np.zeros(50), np.zeros(25)+1, np.zeros(25)+2]
trialorder_test=[np.zeros(0), np.zeros(0)+1, np.zeros(0)+2]
trialorder_test=np.concatenate(trialorder_test)
trialorderlist=np.concatenate([trialorder_learn, trialorder_test])




print ("trialorderlist")
print (trialorderlist)

#print ('Target Postition:', target_position_order)




# list of random float between a range
jitterlist = []
# Set a length of the list to 10
for i in range(0, len(trialorderlist)):
    # any random float between 50.50 to 500.50
    # don't use round() if you need number as it is
    x = round(random.uniform(0.6, 0.9), 2)
    jitterlist.append(x)

# Reward order
if int(expInfo['Reinforcement'])==0:
    reward_order_learn = [np.zeros(40)+0, np.zeros(40)+0, np.zeros(40)+0, np.zeros(40)+0,
    np.zeros(40)+0, np.zeros(40)+0, np.zeros(40)+0, np.zeros(40)+0, np.zeros(40)+0, np.zeros(40)+0] #neutral
    reward_bank=0
elif int(expInfo['Reinforcement'])==1:
    reward_order_learn = [np.zeros(40)+1, np.zeros(40)+1, np.zeros(40)+1, np.zeros(40)+1, 
    np.zeros(40)+1, np.zeros(40)+1, np.zeros(40)+1, np.zeros(40)+1, np.zeros(40)+1, np.zeros(40)+1] #gain
    reward_bank=0 # aufsteigend in der gain Bedingung
elif int(expInfo['Reinforcement'])==2:
    reward_order_learn = [np.zeros(40)+2, np.zeros(40)+2, np.zeros(40)+2, np.zeros(40)+2,
    np.zeros(40)+2, np.zeros(40)+2, np.zeros(40)+2, np.zeros(40)+2, np.zeros(40)+2, np.zeros(40)+2] #loss
    reward_bank=4000 # absteigend in der loss Bedingung

reward_order_learn=np.concatenate(reward_order_learn)
reward_order_test=[np.zeros(0)+2] # [0,0]: no reward for reproduce trials
reward_order_test=np.concatenate(reward_order_test)
reward_order_list=np.concatenate([reward_order_learn, reward_order_test])

print("reward_order_list")
print(reward_order_list)
print(reward_bank)

# Rotation order
Rotation_angle = (int(expInfo["Rotation_angle"]))
degree_rot_A=(((-Rotation_angle)/180.)*np.pi)
degree_rot_B=(((Rotation_angle)/180.)*np.pi)
rotation_order_learn=[np.zeros(40),np.zeros(40)+1,np.zeros(40),np.zeros(40)+1, np.zeros(40), 
np.zeros(40)+1, np.zeros(40), np.zeros(40)+1, np.zeros(40), np.zeros(40)+1]
rotation_order_learn=np.concatenate(rotation_order_learn)
#rotation_order_test=[np.zeros(25)+2, np.zeros(25)+1, np.zeros(25)+2, np.zeros(25)+1]
rotation_order_test=[np.zeros(0)+2, np.zeros(0)+1, np.zeros(0)+2, np.zeros(0)+1]
rotation_order_test=np.concatenate(rotation_order_test)
rotation_order_list=np.concatenate([rotation_order_learn, rotation_order_test])
rotation_id = copy.copy(rotation_order_list)
print("rotation_id")
print(rotation_id)

acqServer.toggleAcquisition()

# change rotation index (1/2) to actual rotation degree
# fuer aktuelles Experiment irrelevant, da Rotation immer in die gleiche Richtung erfolgt
for n,i in enumerate(rotation_order_list):
    if i==0:
        rotation_order_list[n]=0
for n,i in enumerate(rotation_order_list):
    if i==1:
        rotation_order_list[n]=degree_rot_A
for n,i in enumerate(rotation_order_list):
    if i==2:
        rotation_order_list[n]=degree_rot_B
rotation_order_list_sin=np.sin(rotation_order_list)
rotation_order_list_cos=np.cos(rotation_order_list)



x, y = [None, None]
joystick = type('', (), {})() # Create an object to use as a name space
joystick.device = None
joystick.device_number = 0
joystick.joystickClock = core.Clock()
joystick.buttons = []
joystick.xFactor = 1
joystick.yFactor = 1

try:
    numJoysticks = joysticklib.getNumJoysticks()
    if numJoysticks > 0:
        joystick.device = joysticklib.Joystick(0)
        if win.units == 'height':
            joystick.xFactor = 0.5 * win.size[0]/win.size[1]
            joystick.yFactor = 0.5
    else:
        joystick.device = fakejoysticklib.Joystick(0)
        logging.warning("joystick_{}: Using keyboard+mouse emulation 'ctrl' + 'Alt' + digit.".format(joystick.device_number))
except Exception:
    pass
    
if not joystick.device:
    logging.error('No joystick/gamepad device found.')
    core.quit()

joystick.status = None
joystick.clock = core.Clock()
joystick.numButtons = joystick.device.getNumButtons()
joystick.getNumButtons = joystick.device.getNumButtons
joystick.oldButtonState = joystick.device.getAllButtons()[:]
joystick.getAllButtons = joystick.device.getAllButtons
joystick.getX = lambda: joystick.xFactor * joystick.device.getX()
joystick.getY = lambda: joystick.yFactor * joystick.device.getY() * (-1)



circle_outside = visual.Polygon(
    win=win, name='circle_outside',
    edges=32, size=(0.15, 0.15),
    ori=0, pos=pos_target_outside,
    lineWidth=1, lineColor=[1,1,1], lineColorSpace='rgb',
    fillColor=[1,1,1], fillColorSpace='rgb',
    opacity=1, depth=-7.0, interpolate=True)
target_outside = visual.Polygon(
    win=win, name='target_outside',
    edges=32, size=(0.15, 0.15),
    ori=0, pos=pos_target_outside,
    lineWidth=1, lineColor=[1,0,0], lineColorSpace='rgb',
    fillColor=[1,-1,-1], fillColorSpace='rgb',
    opacity=1, depth=-8.0, interpolate=True)

circle_center = visual.Polygon(
    win=win, name='circle_center',
    edges=32, size=(0.15, 0.15),
    ori=0, pos=(0, 0),
    lineWidth=1, lineColor=[1,1,1], lineColorSpace='rgb',
    fillColor=[1,1,1], fillColorSpace='rgb',
    opacity=1, depth=-15.0, interpolate=True)
joy_circle = visual.Polygon(
    win=win, name='joy_circle',
    edges=32, size = (0.04,0.04),
    ori=0, pos=[0,0],
    lineWidth=1, lineColor=[-1,-1,-1], lineColorSpace='rgb',
    fillColor=[-1,-1,-1], fillColorSpace='rgb',
    opacity=1, depth=-22.0, interpolate=True)
target_center = visual.Polygon(win=win, name='target_center',
    edges = 90, size=[0.15, 0.15],
    ori=0, pos=[0, 0],
    lineWidth=1, lineColor=[1,0,0], lineColorSpace='rgb',
    fillColor=[1,-1,-1], fillColorSpace='rgb',
    opacity=1,depth=-19.0, interpolate=True)

target_point = visual.Polygon(
    win=win, name='target_point',
    edges=32, size=(0.05, 0.05),
    ori=0, pos=pos_target_outside,
    lineWidth=1, lineColor=[1,1,1], lineColorSpace='rgb',
    fillColor=[1,1,1], fillColorSpace='rgb',
    opacity=1, depth=-20.0, interpolate=True)

shoot_circle =visual.Circle (win, radius=0.02, fillColor= 'yellow' )

# rectangle: pos = center of stimulus, ori in degree not in rad
# width = 0.2 equals circle diameter. 0.8485 = distance from center to circle

text_reward_trial_cue_seq= visual.TextStim(win=win, ori=0, name='text_reward_trail_cue_seq',
    text='default text',    font='Arial',
    pos=[0, -0.2], height=0.1, wrapWidth=None,
    color='white', colorSpace='rgb', opacity=1,
    depth=0.0)


# Initialize components for Routine "reward_info"
reward_infoClock = core.Clock()

happy_emoji = visual.ImageStim(
    win=win, name='happy_emoji',
    image=u'C:/Users/AGNetworkPlasticity/Desktop/Marian/JoystickTask/Emj_pos.png', mask=None,
    ori=0, pos=(0, 0.2), size=(0.5, 0.5),
    color=[1,1,1], colorSpace='rgb', opacity=1,
    flipHoriz=False, flipVert=False,
    texRes=128, interpolate=True, depth=0.0)
sad_emoji = visual.ImageStim(
    win=win, name='sad_emoji',
    image=u'C:/Users/AGNetworkPlasticity/Desktop/Marian/JoystickTask/Emj_neg.png', mask=None,
    ori=0, pos=(0, 0.2), size=(0.5, 0.5),
    color=[1,1,1], colorSpace='rgb', opacity=1,
    flipHoriz=False, flipVert=False,
    texRes=128, interpolate=True, depth=0.0)

grey_image = visual.ImageStim(
    win=win, name='grey_image',
    image=u'C:/Users/AGNetworkPlasticity/Desktop/Marian/JoystickTask/grey_circle.png', mask=None,
    ori=0, pos=(0, 0.2), size=(0.5, 0.5),
    color=[1,1,1], colorSpace='rgb', opacity=1,
    flipHoriz=False, flipVert=False,
    texRes=128, interpolate=True, depth=0.0)

reward_instr = visual.TextStim(win=win, name='reward_instr',
    #text=u'Gewinn\\nReward GAINED\\nCurrent Point Balance: %s %(reward_bank))',
    text=u'GEWINN\\nAktueller Punktestand: %s %(reward_bank))',
    font=u'Arial',
    pos=(0, -0.25), height=0.1, wrapWidth=None, ori=0, 
    color=u'white', colorSpace='rgb', opacity=1, 
    languageStyle='LTR',
    depth=0.0);

# Initialize components for Routine "end"
endClock = core.Clock()
text_end = visual.TextStim(win=win, name='text_end',
    text=u'Vielen Dank f\xfcr Deine Teilnahme!\\nDu hast folgenden Gewinn erzielt: %s %(trial_bank_status))' ,
    font='Arial',
    pos=(0, 0), height=0.1, wrapWidth=None, ori=0, 
    color='white', colorSpace='rgb', opacity=1, 
    languageStyle='LTR',
    depth=0.0);

# Create some handy timers
globalClock = core.Clock()  # to track the time since experiment started
routineTimer = core.CountdownTimer()  # to track time remaining of each (non-slip) routine 

# ------Prepare to start Routine "beginning_instruction"-------
t = 0
beginning_instructionClock.reset()  # clock
frameN = -1
continueRoutine = True
# update component parameters for each repeat
resp_spacebar = event.BuilderKeyResponse()
# keep track of which components have finished
beginning_instructionComponents = [text, resp_spacebar]
for thisComponent in beginning_instructionComponents:
    if hasattr(thisComponent, 'status'):
        thisComponent.status = NOT_STARTED


# -------Start Routine "beginning_instruction"-------
while continueRoutine:
    # get current time
    t = beginning_instructionClock.getTime()
    frameN = frameN + 1  # number of completed frames (so 0 is the first frame)
    # update/draw components on each frame
        
    # *text* updates
    if t >= 0.0 and text.status == NOT_STARTED:
        # keep track of start time/frame for later
        text.tStart = t
        text.frameNStart = frameN  # exact frame index
        text.setAutoDraw(True)
        
    # *resp_spacebar* updates
    if t >= 0.0 and resp_spacebar.status == NOT_STARTED:
        # keep track of start time/frame for later
        resp_spacebar.tStart = t
        resp_spacebar.frameNStart = frameN  # exact frame index
        resp_spacebar.status = STARTED
        # keyboard checking is just starting
        win.callOnFlip(resp_spacebar.clock.reset)  # t=0 on next screen flip
        event.clearEvents(eventType='keyboard')
    if resp_spacebar.status == STARTED:
        theseKeys = event.getKeys(keyList=['space'])
            
        # check for quit:
        if "escape" in theseKeys:
            endExpNow = True
            acqServer.toggleAcquisition()
        if len(theseKeys) > 0:  # at least one key was pressed
            resp_spacebar.keys = theseKeys[-1]  # just the last key pressed
            resp_spacebar.rt = resp_spacebar.clock.getTime()
            # a response ends the routine
            continueRoutine = False
        
    # check if all components have finished
    if not continueRoutine:  # a component has requested a forced-end of Routine
        break
    continueRoutine = False  # will revert to True if at least one component still running
    for thisComponent in beginning_instructionComponents:
        if hasattr(thisComponent, "status") and thisComponent.status != FINISHED:
            continueRoutine = True
            break  # at least one component has not yet finished
        
    # check for quit (the Esc key)
    if endExpNow or event.getKeys(keyList=["escape"]):
        core.quit()
        acqServer.toggleAcquisition()

        
    # refresh the screen
    if continueRoutine:  # don't flip if this routine is over or we'll get a blank screen
        win.flip()

# -------Ending Routine "beginning_instruction"-------
for thisComponent in beginning_instructionComponents:
    if hasattr(thisComponent, "setAutoDraw"):
        thisComponent.setAutoDraw(False)
# check responses
if resp_spacebar.keys in ['', [], None]:  # No response was made
    resp_spacebar.keys=None
thisExp.addData('resp_spacebar.keys',resp_spacebar.keys)
if resp_spacebar.keys != None:  # we had a response
    thisExp.addData('resp_spacebar.rt', resp_spacebar.rt)
thisExp.nextEntry()
# the Routine "beginning_instruction" was not non-slip safe, so reset the non-slip timer
routineTimer.reset()



# set up handler to look after randomisation of conditions etc
trials = data.TrialHandler(nReps=len(trialorderlist), method='random', 
    extraInfo=expInfo, originPath=-1,
    trialList=[None],
    seed=None, name='trials')
thisExp.addLoop(trials)  # add the loop to the experiment
thisTrial = trials.trialList[0]  # so we can initialise stimuli with some values
# abbreviate parameter names if possible (e.g. rgb = thisTrial.rgb)
if thisTrial != None:
    for paramName in thisTrial:
        exec('{} = thisTrial[paramName]'.format(paramName))

for thisTrial in trials:
    #######start AcqKnowledge Data Acquisition and feed Channel Data into analog_x and analog_y list
    #acqServer.toggleAcquisition () #works like a switch, 1st time --> on; 2nd time --> off needs to be on the whole time unless there is a break
    ###### AcqKnowledge Code end 
    currentLoop = trials
    # abbreviate parameter names if possible (e.g. rgb = thisTrial.rgb)
    if thisTrial != None:
        for paramName in thisTrial:
            exec('{} = thisTrial[paramName]'.format(paramName))
        
        
    seq_id.append(int(trialorderlist[trialnum]))
    reward_id.append(int(reward_order_list[trialnum]))
    rotation_angle.append((rotation_order_list[trialnum]))
 

    if len(seq_id)-1 in (120,280): 
        # ------Prepare to start Routine "break_instruction"-------
        t = 0
        break_instructionClock.reset()  # clock
        frameN = -1
        continueRoutine = True
        # update component parameters for each repeat
        key_resp_3 = event.BuilderKeyResponse()
        # keep track of which components have finished
        break_instructionComponents = [text_2, key_resp_3]
        for thisComponent in break_instructionComponents:
            if hasattr(thisComponent, 'status'):
                thisComponent.status = NOT_STARTED
            
        # -------Start Routine "break_instruction"-------
        while continueRoutine:
            # get current time
            t = break_instructionClock.getTime()
            frameN = frameN + 1  # number of completed frames (so 0 is the first frame)
            # update/draw components on each frame
                
            # *text_2* updates
            if t >= 0.0 and text_2.status == NOT_STARTED:
                # keep track of start time/frame for later
                text_2.tStart = t
                text_2.frameNStart = frameN  # exact frame index
                text_2.setAutoDraw(True)
                
            # *key_resp_3* updates
            if t >= 0.0 and key_resp_3.status == NOT_STARTED:
                # keep track of start time/frame for later
                key_resp_3.tStart = t
                key_resp_3.frameNStart = frameN  # exact frame index
                key_resp_3.status = STARTED
                # keyboard checking is just starting
                win.callOnFlip(key_resp_3.clock.reset)  # t=0 on next screen flip
                event.clearEvents(eventType='keyboard')
            if key_resp_3.status == STARTED:
                theseKeys = event.getKeys(keyList=['space'])
                    
                # check for quit:
                if "escape" in theseKeys:
                    endExpNow = True
                    acqServer.toggleAcquisition()
                if len(theseKeys) > 0:  # at least one key was pressed
                    key_resp_3.keys = theseKeys[-1]  # just the last key pressed
                    key_resp_3.rt = key_resp_3.clock.getTime()
                    # a response ends the routine
                    continueRoutine = False
                
            # check if all components have finished
            if not continueRoutine:  # a component has requested a forced-end of Routine
                break
            continueRoutine = False  # will revert to True if at least one component still running
            for thisComponent in break_instructionComponents:
                if hasattr(thisComponent, "status") and thisComponent.status != FINISHED:
                    continueRoutine = True
                    break  # at least one component has not yet finished
                
            # check for quit (the Esc key)
            if endExpNow or event.getKeys(keyList=["escape"]):
                acqServer.toggleAcquisition()
                ##############################################################
                ##############################################################
                ###############################################################
                # hier save file einfuegen
                    # -------Ending Routine "sequence_trial"-------
                for thisComponent in sequence_trialComponents:
                    if hasattr(thisComponent, "setAutoDraw"):
                        thisComponent.setAutoDraw(False)
                trialnum += 1
                # store data for trials (TrialHandler)
                trials.addData('joystick.x', joystick.x)
                trials.addData('joystick.y', joystick.y)
                trials.addData('joystick.time', joystick.time)
                [trials.addData('joystick.button_{0}'.format(i), joystick.buttonLogs[i]) for i in joystick.activeButtons if len(joystick.buttonLogs[i])]
                # check responses
                if key_resp_space.keys in ['', [], None]:  # No response was made
                    key_resp_space.keys=None
                trials.addData('key_resp_space.keys',key_resp_space.keys)
                if key_resp_space.keys != None:  # we had a response
                    trials.addData('key_resp_space.rt', key_resp_space.rt)
                # the Routine "sequence_trial" was not non-slip safe, so reset the non-slip timer
                routineTimer.reset()
                thisExp.nextEntry()
                thisExp.saveAsWideText(filename+'.csv')
                thisExp.saveAsPickle(filename)
                logging.flush()
                # make sure everything is closed down
                thisExp.abort()  # or data files will save again on exit
                win.close()
                ########################################################################
                ########################################################################
                ########################################################################
                core.quit()
            
            # refresh the screen
            if continueRoutine:  # don't flip if this routine is over or we'll get a blank screen
                win.flip()
            
        # -------Ending Routine "break_instruction"-------
        for thisComponent in break_instructionComponents:
            if hasattr(thisComponent, "setAutoDraw"):
                thisComponent.setAutoDraw(False)
        # check responses
        if key_resp_3.keys in ['', [], None]:  # No response was made
            key_resp_3.keys=None
        trials.addData('key_resp_3.keys',key_resp_3.keys)
        if key_resp_3.keys != None:  # we had a response
            trials.addData('key_resp_3.rt', key_resp_3.rt)
        # the Routine "break_instruction" was not non-slip safe, so reset the non-slip timer
        routineTimer.reset()
        
    # ------Prepare to start Routine "sequence_trial"-------
    t = 0
    targets_reached=0 # re-sets number of already reached targets (targets_reached==8 sequence will terminate)
    target_status=0 # always start with center target
    sequence_trialClock.reset()  # clock
    frameN = -1
    continueRoutine = True
         
    # update sequnece information for upcomming trial
    if int(reward_id[-1])==0:
        text_reward_trial_cue_seq.setText('Neutraler Durchgang.')
        text_reward_trial_cue_seq.setColor("white")
    elif int(reward_id[-1]==2):
        text_reward_trial_cue_seq.setText('Du kannst verlieren!')
        text_reward_trial_cue_seq.setColor("white")
    elif int(reward_id[-1]==1):
        text_reward_trial_cue_seq.setText('Du kannst Punkte gewinnen!')
        text_reward_trial_cue_seq.setColor("white")
    
    # update component parameters for each repeat
    #######################################################
    ######## hier oder doch aussenrum um den ganzen Loop?!
    joystick.activeButtons=[i for i in range(joystick.numButtons)]
    # setup some python lists for storing info about the joystick
    joystick.x = []
    joystick.y = []
    joystick.buttonLogs = [[] for i in range(joystick.numButtons)]
    joystick.time = []
    gotValidClick = False  # until a click is received
    #joystick.joystickClock.reset()
    key_resp_space = event.BuilderKeyResponse()
    # keep track of which components have finished
    sequence_trialComponents = [joystick, key_resp_space, circle_outside, target_outside,  circle_center, joy_circle, target_center, 
    text_reward_trial_cue_seq, target_point, ]
    
    for thisComponent in sequence_trialComponents:
        if hasattr(thisComponent, 'status'):
            thisComponent.status = NOT_STARTED
    
    # -------Start Routine "sequence_trial"-------
    joy_x=[]
    joy_y=[]
    analog_x = []
    analog_y = []
    joy_xscal = []
    joy_yscal = []
    rotate_x=[]
    rotate_y=[]
    #cursor_rotate_x=[]
    #cursor_rotate_y=[]
    target_times=[]
    target_times_joy=[]
    reaction_times = []
    reaction_times_joy = []
    sequence_times=[]
    target_timecourse = []
    y_coordinates = []
    x_coordinates = []
    distance = []


    while continueRoutine:
        #print ([joy_x, joy_y])
        # get current time
        t = sequence_trialClock.getTime()
        frameN = frameN + 1  # number of completed frames (so 0 is the first frame)
        # update/draw components on each frame
        #### sequence instruction
        # *text_trial_cue_seq* updates
        if trialnum < 0 and  t >= 0.0 and text_reward_trial_cue_seq.status == NOT_STARTED:
            # keep track of start time/frame for later
            text_reward_trial_cue_seq.tStart = t  # underestimates by a little under one frame
            text_reward_trial_cue_seq.frameNStart = frameN  # exact frame index
            text_reward_trial_cue_seq.setAutoDraw(True)
        if text_reward_trial_cue_seq.status == STARTED and t >= (jitterlist[trialnum]): #most of one frame period left
            #text_reward_trial_cue_seq.setAutoDraw(False)
            text_reward_trial_cue_seq.setAutoDraw(False)

        if trialnum >= 0 and  t >= 0.0 and text_reward_trial_cue_seq.status == NOT_STARTED:
            # keep track of start time/frame for later
            text_reward_trial_cue_seq.tStart = t  # underestimates by a little under one frame
            text_reward_trial_cue_seq.frameNStart = frameN  # exact frame index
            text_reward_trial_cue_seq.setAutoDraw(True)
        if text_reward_trial_cue_seq.status == STARTED and t >= (jitterlist[trialnum]): #most of one frame period left
            text_reward_trial_cue_seq.setAutoDraw(False)



        # *joystick* updates
        ## hier t >= 2.0, damit trial time nicht die instruction beinhaltet
        if t >= (jitterlist[trialnum]) and joystick.status == NOT_STARTED:
            # keep track of start time/frame for later
            joystick.tStart = t
            joystick.frameNStart = frameN  # exact frame index
            joystick.status = STARTED
            # eingefuegt, um Zeit ab joystick onset zu loggen und nicht ab routine onset
            joystick.joystickClock.reset()
        if joystick.status == STARTED:  # only update if started and not stopped!
            joystick.newButtonState = joystick.getAllButtons()[:] 
            joystick.pressedButtons = [i for i in range(joystick.numButtons) if joystick.newButtonState[i] and not joystick.oldButtonState[i]]
            joystick.releasedButtons = [i for i in range(joystick.numButtons) if not joystick.newButtonState[i] and joystick.oldButtonState[i]]
            joystick.newPressedButtons = [i for i in joystick.activeButtons if i in joystick.pressedButtons]
            joystick.buttons = joystick.newPressedButtons
            #[logging.data("joystick_{}_button: {}, pos=({:1.4f},{:1.4f})".format(joystick.device_number, i, joystick.getX(), joystick.getY()) for i in joystick.pressedButtons]
            #nächste Zeile probehalber auskommentiert am 25.08.2021
            #x, y = joystick.getX(), joystick.getY()
            #joystick.x.append(x)
            #joystick.y.append(y)
            [joystick.buttonLogs[i].append(int(joystick.newButtonState[i])) for i in joystick.activeButtons]
            joystick.time.append(joystick.joystickClock.getTime())
            # rotate joystick coordinates
            joy_x.append(analog_x[-1])
            joy_y.append(analog_y[-1])
            joy_xscal.append (0.5* analog_x[-1])
            joy_yscal.append (0.5*analog_y[-1])
            #cursor_rotate_x.append((joy_xscal[-1]*(rotation_order_list_cos[trialnum]))-(joy_yscal[-1]*(rotation_order_list_sin[trialnum])))
            #cursor_rotate_y.append((joy_xscal[-1]*(rotation_order_list_sin[trialnum]))+(joy_yscal[-1]*(rotation_order_list_cos[trialnum])))
            rotate_x.append(((analog_x[-1]-0.00326)*(rotation_order_list_cos[trialnum]))-((analog_y[-1]-0.015925)*(rotation_order_list_sin[trialnum])))
            rotate_y.append(((analog_x[-1]-0.00326)*(rotation_order_list_sin[trialnum]))+((analog_y[-1]-0.015925)*(rotation_order_list_cos[trialnum])))
            distance.append (spatial.distance.euclidean(np.array([rotate_x[-1],rotate_y[-1]]),np.array([0,0])))
            joy_circle.pos = [rotate_x[-1], rotate_y[-1]]
            #scale rotate_x and rotate_y with factor 1.5:
            #rotate_xscal = 1.5*rotate_x[-1]
            #rotate_yscal = 1.5*rotate_y[-1]
            #joy_circle.pos = [rotate_xscal[-1], rotate_yscal[-1]]
            #joy_circle.pos = [joy_x[-1], joy_y[-1]]
            target_timecourse.append(target_status)
            seq_num.append(trialnum)
                
            # get sampled time points 
            seq_time_points = sequence_trialClock.getTime()
            sequence_times.append(seq_time_points) 
            
          

        #### draw all circles ####
            
        # *circle_outside* updates
        if t >= (jitterlist[trialnum]) and circle_outside.status == NOT_STARTED:
            # keep track of start time/frame for later
            circle_outside.tStart = t
            circle_outside.frameNStart = frameN  # exact frame index
            circle_outside.setAutoDraw(True)
            
            
        # *circle_center* updates
        if t >= (jitterlist[trialnum]) and circle_center.status == NOT_STARTED:
            # keep track of start time/frame for later
            circle_center.tStart = t
            circle_center.frameNStart = frameN  # exact frame index
            circle_center.setAutoDraw(True)


        # *joy_circle* updates
        if t >= (jitterlist[trialnum]) and joy_circle.status == NOT_STARTED:
            # keep track of start time/frame for later
            joy_circle.tStart = t
            joy_circle.frameNStart = frameN  # exact frame index
            joy_circle.setAutoDraw(True)


        if joy_circle.status == STARTED:  # only update if drawing
            #joy_circle.setPos((x, y), log=False)
            joy_circle.setAutoDraw(True)





            # im Falle, dass target_statuts==0, male das target in die Mitte
            if t >= (jitterlist[trialnum]) and (target_status==0):
                # Draw target cirlce in middle
                #print(jitterlist[trialnum])
                target_center.pos=[0,0]
                target_center.tStart = t  # underestimates by a little under one frame
                target_center.frameNStart = frameN
                target_center.setAutoDraw(True)

                # Check whether cursor hits center target
                if ((rotate_x[-1]<=0.03) and (rotate_x[-1]>=-0.03) and (rotate_y[-1]>=-0.03) and (rotate_y[-1]<=0.03)):
                    if targets_reached==sequence_length: 
                        # if 1 outside target was reached and middle circle is touched again
                        #RT=sequence_trialClock.getTime()
                        #RT_joy= joystick.joystickClock.getTime()
                        #trial_times.append(RT)
                        #trial_times_joy.append(RT_joy)
                        #trial_success.append(1)
                        # hier noch einmal mehr flippen, da Darstellung um einen Frame verzögert ist
                        # dadurch erreicht Cursor auch optisch wieder die Mitte
                        win.flip()
                        continueRoutine=False

                    elif seq_id[-1]==0:
                        # create next outside target randomly
                        target_number.append(randint(0,1)) # target number=target index, see targets
                        target_center.pos=targets[(target_number[-1])]
                        #target_times.append(t)
                    elif seq_id[-1]==1 or seq_id[-1]==2:
                        # use predetermined target_order
                        # hier wird die Position des outside targets bestimmt

                        target_number.append(target_order[seq_id[-1]][targets_reached]) # target number=target index, see targets
                        target_center.pos=targets[(target_number[-1])]
                        target_center.size = [0.15,0.15]
                        circle_outside.size = [0.15,0.15]

                    # Draw target circle
                    target_center.tStart = t  # underestimates by a little under one frame
                    target_center.frameNStart = frameN
                    target_center.setAutoDraw(True)
                    target_times.append(globalClock.getTime())
                    target_times_joy.append(joystick.joystickClock.getTime())
                    target_status=1
                    performance_clock = core.Clock()
                    target_point.setAutoDraw(True)
                        


            elif t >= (jitterlist[trialnum]) and (target_status==1):#t
            #from here: Curling task specific Code 
            #shoot-criteria: if last x and y coordinate are different than second last x and y coordinate --> autodraw cursor with gradient calculated from the last 2 x and y coordinates 
                y_coordinates.append(analog_y[-1])
                x_coordinates.append(analog_x[-1])

                if distance[-1] > 0.06:
                    #initial positions
                    diff_d = np.diff(distance)
                    if len(np.where(diff_d<0)[0])==0: 
                        center = [0, 0]
                        shoot_point = rotate_x[-1], rotate_y[-1]
                    else:
                        center_index =np.where(diff_d<0)[0][-1]+1
                        center = rotate_x[center_index], rotate_y[center_index]
                        shoot_point = rotate_x[-1],rotate_y[-1]
                        reaction_times.append (globalClock.getTime())
                        reaction_times_joy.append(joystick.joystickClock.getTime())
                        start_x = rotate_x [-1]  
                        start_y = rotate_y [-1] 
                    #calculate gradient (grad) 
                    grad= (shoot_point[1] - center[1])/(shoot_point[0]-center[0])
                    ###calculate gradient out of linear regression###
                    #traj = np.array (rotate_x, rotate_y)
                    #traj_uni=np.unique(traj,axis=1)
                    #n=10 #je nach sample Rate dann anpassen mit dem neuen Joystick
                    #start_traj=traj_uni[:,-n:]
                    #x= start_traj [0,:]
                    #y= start_traj [1,:]
                    #x= traj [0,:]
                    #y= traj [1,:]
                    #gradient, intercept, r_value, p_value, std_err = linregress(x,y)
                    # dann in der Gleichung unten grad mit gradient ersetzen und schwupps hat man die gemittelte Steigung von 100 unterschiedlichen Koordinaten 
                    def Curl (z):
                        start_x = z  
                        start_y = grad * z 
                        return (start_x,start_y)
    #radius mal pi in pos x achse größer und neg x achse kleiner;; y = 2*pi*r 
                    z=0  
                    shoot = True 
                    while shoot:
                        if rotate_x[-1]< rotate_x[-2]: #right hand 
                            z -= 0.02
                            joy_circle.pos = Curl(z) # directly update z (x,y) # Frage: wie bekomme ich rotate_x und rotate_y hier geupdatet? ansonsten müsste man mit joy_circle.pos arbeiten 
                            joy_circle.draw () 
                            win.flip ()
                            if joy_circle.pos [0] < -0.6:
                                shoot = False
                                targets_reached+=1 #trial number Zähler 
                                ax_all.append (analog_x)
                                ay_all.append (analog_y)
                                target_times.append(globalClock.getTime())
                                target_times_joy.append(joystick.joystickClock.getTime())
                                target_status=0 
                    # jetzt trial beenden:
                    #RT=sequence_trialClock.getTime()
                                RT=performance_clock.getTime()
                                RT_joy= joystick.joystickClock.getTime()
                                trial_times.append(RT)
                                trial_times_joy.append(RT_joy)
                                trial_success.append(1)
                                analog_x = []
                                analog_y = [] 

                        # hier noch einmal mehr flippen, da Darstellung um einen Frame verzögert ist
                        # dadurch erreicht Cursor auch optisch wieder die Mitte des targets
                                win.flip()
                                continueRoutine=False
                        else: #left hand
                            z+= 0.02
                            joy_circle.pos = Curl(z) # directly update z (x,y)
                            joy_circle.draw () 
                            win.flip ()
                            if joy_circle.pos [0] > 0.6: #Abbruchkriterium bisher bei Überschreitung der x Koordinate des outside_targets  
                                shoot = False
                                targets_reached+=1 #soll ich das drin lassen? was müsste ich dann umschreiben falls ich es rausnehme?
                                #targets_reached: if joy_circle.pos in (y) range vom (outside_target): targets_reached +=1 
                                #else : targets_reached +=0
                                ax_all.append(analog_x)
                                ay_all.append (analog_y)
                        
                                target_times.append(globalClock.getTime())
                                target_times_joy.append(joystick.joystickClock.getTime())
                                target_status=0  #target status = 0 ist (male das target wieder in die Mitte)          

                        # jetzt trial beenden:
                        #RT=sequence_trialClock.getTime()
                                RT=performance_clock.getTime()
                                RT_joy= joystick.joystickClock.getTime()
                                trial_times.append(RT)
                                trial_times_joy.append(RT_joy)
                                trial_success.append(1) 
                                analog_x =[]
                                analog_y =[]

                        # hier noch einmal mehr flippen, da Darstellung um einen Frame verzögert ist
                        # dadurch erreicht Cursor auch optisch wieder die Mitte des targets
                                win.flip()
                                continueRoutine=False 

         
        # check if all components have finished
        if not continueRoutine:  # a component has requested a forced-end of Routine
            break
        continueRoutine = False  # will revert to True if at least one component still running
        for thisComponent in sequence_trialComponents:
            if hasattr(thisComponent, "status") and thisComponent.status != FINISHED:
                continueRoutine = True
                break  # at least one component has not yet finished
            
        # check for quit (the Esc key)
        if endExpNow or event.getKeys(keyList=["escape"]):
            acqServer.toggleAcquisition()
            ##############################################################
            ##############################################################
            ###############################################################
            # hier save file einfuegen
                # -------Ending Routine "sequence_trial"-------
            for thisComponent in sequence_trialComponents:
                if hasattr(thisComponent, "setAutoDraw"):
                    thisComponent.setAutoDraw(False)
            trialnum += 1
            # store data for trials (TrialHandler)
            trials.addData('joystick.x', joystick.x)
            trials.addData('joystick.y', joystick.y)
            trials.addData('joystick.time', joystick.time)
            [trials.addData('joystick.button_{0}'.format(i), joystick.buttonLogs[i]) for i in joystick.activeButtons if len(joystick.buttonLogs[i])]
            # check responses
            if key_resp_space.keys in ['', [], None]:  # No response was made
                key_resp_space.keys=None
            trials.addData('key_resp_space.keys',key_resp_space.keys)
            if key_resp_space.keys != None:  # we had a response
                trials.addData('key_resp_space.rt', key_resp_space.rt)
            # the Routine "sequence_trial" was not non-slip safe, so reset the non-slip timer
            routineTimer.reset()
            thisExp.nextEntry()
            thisExp.saveAsWideText(filename+'.csv')
            thisExp.saveAsPickle(filename)
            logging.flush()
            # make sure everything is closed down
            thisExp.abort()  # or data files will save again on exit
            win.close()
            ########################################################################
            ########################################################################
            ########################################################################
            #core.quit()
        
        # refresh the screen
        if continueRoutine:  # don't flip if this routine is over or we'll get a blank screen
            win.flip()
        
    # -------Ending Routine "sequence_trial"-------
    for thisComponent in sequence_trialComponents:
        if hasattr(thisComponent, "setAutoDraw"):
            thisComponent.setAutoDraw(False)
    trialnum += 1
    # store data for trials (TrialHandler)
    #trials.addData('joystick.x', joystick.x)
    #trials.addData('joystick.y', joystick.y)
    #target_times_all.append(target_times)
    trials.addData('joy_x', joy_x)
    trials.addData('joy_y', joy_y)
    trials.addData ('joy_xscal', joy_xscal)
    trials.addData ('joy_yscal', joy_yscal)
    trials.addData('rotate_x', rotate_x)
    trials.addData('rotate_y', rotate_y)
    #trials.addData ('cursor_rotate_x', cursor_rotate_x)
    #trials.addData ('cursor_rotate_y', cursor_rotate_y)
    trials.addData('joystick_time', joystick.time)
    trials.addData('target_times', target_times)
    trials.addData('target_times_joy', target_times_joy)
    trials.addData ('reaction_times', reaction_times)
    trials.addData ('reaction_times_joy', reaction_times_joy)
    trials.addData('trial_times', trial_times)
    trials.addData('trial_times_joy',trial_times_joy)
    trials.addData('RT_joy', RT_joy)
    trials.addData('sequence', seq_id[-1])
    trials.addData('reward', reward_id[-1])
    trials.addData('rotation', rotation_angle[-1])


    # store data for trials (TrialHandler)
    x_all.append(joy_x)
    y_all.append(joy_y)
    xscal_all.append (joy_xscal)
    yscal_all.append (joy_yscal)
    rotate_x_all.append(rotate_x)
    rotate_y_all.append(rotate_y)
    target_times_all.append(target_times)
    target_times_joy_all.append(target_times_joy)
    reaction_times_all.append (reaction_times)
    reaction_times_joy_all.append (reaction_times_joy)
    sequence_times_all.append(sequence_times)
    center_all.append (center)
    target_timecourse_all.append(target_timecourse)
    euc_distances_all.append (distance)
    #rectangle_times_all.append(rectangle_list)
    #trials.addData('target_times_all', target_times_all)
    #[trials.addData('joystick.button_{0}'.format(i), joystick.buttonLogs[i]) for i in joystick.activeButtons if len(joystick.buttonLogs[i])]
        

    #center = np.array([0,0])
    #target = np.array([-0.75,0])
    #target = np.array([targets[0]])
    target = np.array([targets[(target_number[-1])]])
    distance_list = []



    print(([targets[(target_number[-1])]]))


    #### new performance measure ####
            # new reward-criteria: 
    # Winkel aus drei Punkten berechnen
    def compute_angle(p0, p1, p2):
        """p0 = [0,0]
        p1= [pos_target_outside]
        p2 = [joy_circle.pos[-1]]"""

        '''
        given: three points, i.e.
        p0 = [0, 0] = center[0,0]
        p1 = [5, 0] = actual target to be reached
        p2 = [3, 6] = data point (e.g. at half of the trajectory)

        creates two vectors
        returns angle between those vectors in degree

        if cursor passes on the left side of the actual target, the deviation angle will be negative

        '''
        v1 = np.array(p2) - np.array(p0)
        v2 = np.array(p1) - np.array(p0)
    
        angle = np.math.atan2(np.linalg.det([v1,v2]),np.dot(v1,v2)) #angle in radians
        print ('pre_angle:' + str(angle))
        return np.degrees(angle), v1, v2 # convert from radians to degrees here
        print (joy_circle.pos)
        
    angle, V1, V2 = compute_angle(center, pos_target_outside, joy_circle.pos)  
    print("angle:"+ str(angle))
    angle_all.append (angle)
    angle_for_task = np.absolute (angle)


    ################################# 
    # als numpy in txt datei speichern
    #path = "C:/Users/AG_Networkplasticity/Desktop/Joystick_task/single_reach_final/"
    listdic = [x_all, y_all]
    df_output = pd.DataFrame(listdic)
    #df_output.to_excel(path+"output_pandas.xlsx")

    #np.array(x_all).dump(open(path+'output_numpy.npy', 'wb'))
    #np.saveWideText

    np.save(path+'numpys.npy', np.array([x_all, y_all]))
    ################################


    ########################################################################################################################################################
    if (reward_id[-1]==1 or reward_id[-1]==0):
        current_performance = (angle_for_task)
        ##current_trial_time_joy = (trial_times_joy[-1])
        ###zwischen 1 und 14 Grad Abweichung### 
        if ((current_performance) < 0.5) and ((current_performance) > 0):
            if (int(reward_id[-1])==1): # reward 
                reward_bank+= 10
                reward_per_trial = 10
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("green")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" 10 Punkte Gewonnen!\nAktueller Punktestand: %s" %(reward_bank)) # in grün 
                #reward_instr.setText("Winner") 
                reward_success.append(1)
            elif (int(reward_id[-1])==0): #2 = punishment 0= neutral 
                reward_bank+=0
                reward_per_trial = 0
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("white")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" ")
                reward_success.append(1)
                print(reward_success)
                grey_image.setAutoDraw(True)
        if ((current_performance) <1.9 and ((current_performance) > 0.5)):
            if (int(reward_id[-1])==1): #reward 
                reward_bank+= 9
                reward_per_trial = 9 
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("green")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" 9 Punkte Gewonnen!\nAktueller Punktestand: %s" %(reward_bank))
                #reward_instr.setText("Winner") 
                reward_success.append(1)
            elif (int(reward_id[-1])==2 or int(reward_id[-1])==0): #2 = punishment 0= neutral
                reward_bank+=0
                reward_per_trial = 0 
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("green")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" ")
                reward_success.append(1)
                print(reward_success)
                grey_image.setAutoDraw(True)

        if ((current_performance) < 3.3) and ((current_performance) > 1.9):
            if (int(reward_id[-1])==1): #reward 
                reward_bank+= 8
                reward_per_trial = 8
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("green")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" 8 Punkte Gewonnen!\nAktueller Punktestand: %s" %(reward_bank))
                #reward_instr.setText("Winner") 
                reward_success.append(1)
            elif (int(reward_id[-1])==2 or int(reward_id[-1])==0): #2 = punishment 0= neutral
                reward_bank+=0
                reward_per_trial = 0 
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("white")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" ")
                reward_success.append(1)
                print(reward_success)
                grey_image.setAutoDraw(True)

        if ((current_performance) < 4.7) and ((current_performance) > 3.3):
            if (int(reward_id[-1])==1): #reward 
                reward_bank+= 7
                reward_per_trial = 7
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("green")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" 7 Punkte Gewonnen!\nAktueller Punktestand: %s" %(reward_bank))
                #reward_instr.setText("Winner") 
                reward_success.append(1)
            elif (int(reward_id[-1])==2 or int(reward_id[-1])==0): #2 = punishment 0= neutral
                reward_bank+=0
                reward_per_trial = 0 
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("white")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" ")
                reward_success.append(1)
                print(reward_success)
                grey_image.setAutoDraw(True)

        if ((current_performance) < 6.1) and ((current_performance) > 4.7):
            if (int(reward_id[-1])==1): #reward 
                reward_bank+= 6
                reward_per_trial = 6
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("green")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" 6 Punkte Gewonnen!\nAktueller Punktestand: %s" %(reward_bank))
                #reward_instr.setText("Winner") 
                reward_success.append(1)
            elif (int(reward_id[-1])==2 or int(reward_id[-1])==0): #2 = punishment 0= neutral
                reward_bank+=0
                reward_per_trial = 0 
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("white")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" ")
                reward_success.append(1)
                print(reward_success)
                grey_image.setAutoDraw(True)

        if ((current_performance) < 7.5) and ((current_performance) > 6.1):
            if (int(reward_id[-1])==1): #reward 
                reward_bank+= 5
                reward_per_trial = 5
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("green")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" 5 Punkte Gewonnen!\nAktueller Punktestand: %s" %(reward_bank))
                #reward_instr.setText("Winner") 
                reward_success.append(1)
            elif (int(reward_id[-1])==2 or int(reward_id[-1])==0): #2 = punishment 0= neutral
                reward_bank+=0
                reward_per_trial = 0 
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("white")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" ")
                reward_success.append(1)
                print(reward_success)
                grey_image.setAutoDraw(True)

        if ((current_performance) < 8.9) and ((current_performance) > 7.5):
            if (int(reward_id[-1])==1): #reward 
                reward_bank+= 4
                reward_per_trial = 4
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("green")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" 4 Punkte Gewonnen!\nAktueller Punktestand: %s" %(reward_bank))
                #reward_instr.setText("Winner") 
                reward_success.append(1)
            elif (int(reward_id[-1])==2 or int(reward_id[-1])==0): #2 = punishment 0= neutral
                reward_bank+=0
                reward_per_trial = 0 
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("white")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" ")
                reward_success.append(1)
                print(reward_success)
                grey_image.setAutoDraw(True)

        if ((current_performance) < 10.3) and ((current_performance) > 8.9):
            if (int(reward_id[-1])==1): #reward 
                reward_bank+= 3
                reward_per_trial = 3
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("green")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" 3 Punkte Gewonnen!\nAktueller Punktestand: %s" %(reward_bank))
                #reward_instr.setText("Winner") 
                reward_success.append(1)
            elif (int(reward_id[-1])==2 or int(reward_id[-1])==0): #2 = punishment 0= neutral
                reward_bank+=0
                reward_per_trial = 0 
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("white")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" ")
                reward_success.append(1)
                print(reward_success)
                grey_image.setAutoDraw(True)

        if ((current_performance) < 11.7) and ((current_performance) > 10.3):
            if (int(reward_id[-1])==1): #reward 
                reward_bank+= 2
                reward_per_trial = 2
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("green")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" 2 Punkte Gewonnen!\nAktueller Punktestand: %s" %(reward_bank))
                #reward_instr.setText("Winner") 
                reward_success.append(1)
            elif (int(reward_id[-1])==2 or int(reward_id[-1])==0): #2 = punishment 0= neutral
                reward_bank+=0
                reward_per_trial = 0 
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("white")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" ")
                reward_success.append(1)
                print(reward_success)
                grey_image.setAutoDraw(True)

        if ((current_performance) < 13.1) and ((current_performance) > 11.7):
            if (int(reward_id[-1])==1): #reward 
                reward_bank+= 1
                reward_per_trial = 1
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("green")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" 1 Punkt Gewonnen!\nAktueller Punktestand: %s" %(reward_bank))
                #reward_instr.setText("Winner") 
                reward_success.append(1)
            elif (int(reward_id[-1])==2 or int(reward_id[-1])==0): #2 = punishment 0= neutral
                reward_bank+=0
                reward_per_trial = 0 
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("white")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" ")
                reward_success.append(1)
                print(reward_success)
                grey_image.setAutoDraw(True)

        if ((current_performance) > 13.1):
            if (int(reward_id[-1])==1): #reward 
                reward_bank+= 0
                reward_per_trial = 0 
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("white")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" Kein Gewinn!\nAktueller Punktestand: %s" %(reward_bank))
                #reward_instr.setText("Winner") 
                reward_success.append(1)
            elif (int(reward_id[-1])==2 or int(reward_id[-1])==0): #2 = punishment 0= neutral
                reward_bank+=0
                reward_per_trial = 0 
                reward_amount_per_trial_list.append (reward_per_trial)
                trial_bank_status.append(reward_bank)
                reward_instr.setColor("white")
                reward_instr.setHeight(0.12)
                reward_instr.setText(" ")
                reward_success.append(1)
                print(reward_success)
                grey_image.setAutoDraw(True) 

        reward_bank_list.append(reward_bank)


        t = 0
        reward_infoClock.reset()  # clock
        frameN = -1
        continueRoutine = True
        routineTimer.add(2.100000)
            
        reward_infoComponents = [reward_instr]
            
        for thisComponent in reward_infoComponents:
            if hasattr(thisComponent, 'status'):
                thisComponent.status = NOT_STARTED
            
        # -------Start Routine "reward_info"-------
        while continueRoutine:
            # get current time
            t = reward_infoClock.getTime()
            frameN = frameN + 1  # number of completed frames (so 0 is the first frame)
                
            # update/draw components on each frame
                
            # *reward_instr* updates
            if t >= 0.0 and reward_instr.status == NOT_STARTED:
                # keep track of start time/frame for later
                reward_instr.tStart = t
                reward_instr.frameNStart = frameN  # exact frame index
                reward_instr.setAutoDraw(True)
            frameRemains = 0.0 + 1.5- win.monitorFramePeriod * 0.75  # most of one frame period left
            if reward_instr.status == STARTED and t >= frameRemains:
                reward_instr.setAutoDraw(False)
                happy_emoji.setAutoDraw(False)
                sad_emoji.setAutoDraw(False)
                grey_image.setAutoDraw(False)
                
                
            # check if all components have finished
            if not continueRoutine:  # a component has requested a forced-end of Routine
                break
            continueRoutine = False  # will revert to True if at least one component still running
            for thisComponent in reward_infoComponents:
                if hasattr(thisComponent, "status") and thisComponent.status != FINISHED:
                    continueRoutine = True
                    break  # at least one component has not yet finished
                
            # check for quit (the Esc key)
            if endExpNow or event.getKeys(keyList=["escape"]):
                acqServer.toggleAcquisition()
                core.quit()
                
            # refresh the screen
            if continueRoutine:  # don't flip if this routine is over or we'll get a blank screen
                win.flip()
            
        # -------Ending Routine "reward_info"-------
        for thisComponent in reward_infoComponents:
            if hasattr(thisComponent, "setAutoDraw"):
                thisComponent.setAutoDraw(False)
            

        # the Routine "reward_info" was not non-slip safe, so reset the non-slip timer
        routineTimer.reset()
            
        # hier auskommentiert, um leere Zeilen im csv-output zu vermeiden
        #thisExp.nextEntry()

    # negatives Feedback für alle Abweichungswinkel ab hier(Neutral ist schon oben abgedeckt) 
    elif (reward_id[-1]==2):
        current_performance = (angle_for_task)
        ##current_trial_time_joy = (trial_times_joy[-1])
        ###zwischen 10 und 15 Grad Abweichung### 

        ####bei negativem Reinforcement, wie machen wir es da? --> 0-5 --> 0 Punkte abgezogen, 5-10 --> 5 Punkte abgezogen, 10-15 --> 10 Punkte abgezogen ab 15 --> 15 Punkte abgezogen
        if ((current_performance) > 13.1): # note von Marian: 14 weil sonst eine horizontale Bewegung nach außen weniger Punkte abzieht 
            reward_bank-=10
            reward_per_trial = -10
            reward_amount_per_trial_list.append (reward_per_trial)
            trial_bank_status.append(reward_bank)
            reward_instr.setColor("red")
            reward_instr.setHeight(0.12)
            reward_instr.setText("10 Punkte Verloren!\nAktueller Punktestand: %s" %(reward_bank))
            reward_success.append(0)

        elif ((current_performance) > 11.7) and (current_performance< 13.1):
            reward_bank-=9
            reward_per_trial = -9
            trial_bank_status.append(reward_bank)
            reward_amount_per_trial_list.append (reward_per_trial) 
            reward_instr.setColor("red")
            reward_instr.setHeight(0.12)
            reward_instr.setText("9 Punkte Verloren!\nAktueller Punktestand: %s" %(reward_bank))
            reward_success.append(0)

        elif ((current_performance) > 10.3) and (current_performance< 11.7):
            reward_bank-=8
            reward_per_trial = -8
            reward_amount_per_trial_list.append (reward_per_trial) 
            trial_bank_status.append(reward_bank)
            reward_instr.setColor("red")
            reward_instr.setHeight(0.12)
            reward_instr.setText("8 Punkte Verloren!\nAktueller Punktestand: %s" %(reward_bank))
            reward_success.append(0)

        elif ((current_performance) > 8.9) and (current_performance< 10.3):
            reward_bank-=7
            reward_per_trial = -7
            reward_amount_per_trial_list.append (reward_per_trial) 
            trial_bank_status.append(reward_bank)
            reward_instr.setColor("red")
            reward_instr.setHeight(0.12)
            reward_instr.setText("7 Punkte Verloren!\nAktueller Punktestand: %s" %(reward_bank))
            reward_success.append(0)

        elif ((current_performance) > 7.5) and (current_performance< 8.9):
            reward_bank-=6
            reward_per_trial = -6
            reward_amount_per_trial_list.append (reward_per_trial) 
            trial_bank_status.append(reward_bank)
            reward_instr.setColor("red")
            reward_instr.setHeight(0.12)
            reward_instr.setText("6 Punkte Verloren!\nAktueller Punktestand: %s" %(reward_bank))
            reward_success.append(0)

        elif ((current_performance) > 6.1) and (current_performance< 7.5):
            reward_bank-=5
            reward_per_trial = -5
            reward_amount_per_trial_list.append (reward_per_trial) 
            trial_bank_status.append(reward_bank)
            reward_instr.setColor("red")
            reward_instr.setHeight(0.12)
            reward_instr.setText("5 Punkte Verloren!\nAktueller Punktestand: %s" %(reward_bank))
            reward_success.append(0)

        elif ((current_performance) > 4.7) and (current_performance< 6.1):
            reward_bank-=4
            reward_per_trial = -4
            reward_amount_per_trial_list.append (reward_per_trial) 
            trial_bank_status.append(reward_bank)
            reward_instr.setColor("red")
            reward_instr.setHeight(0.12)
            reward_instr.setText("4 Punkte Verloren!\nAktueller Punktestand: %s" %(reward_bank))
            reward_success.append(0)

        elif ((current_performance) > 3.3) and (current_performance< 4.7):
            reward_bank-=3
            reward_per_trial = -3
            reward_amount_per_trial_list.append (reward_per_trial) 
            trial_bank_status.append(reward_bank)
            reward_instr.setColor("red")
            reward_instr.setHeight(0.12)
            reward_instr.setText("3 Punkte Verloren!\nAktueller Punktestand: %s" %(reward_bank))
            reward_success.append(0)

        elif ((current_performance) > 1.9) and (current_performance< 3.3):
            reward_bank-=2
            reward_per_trial = -2
            reward_amount_per_trial_list.append (reward_per_trial) 
            trial_bank_status.append(reward_bank)
            reward_instr.setColor("red")
            reward_instr.setHeight(0.12)
            reward_instr.setText("2 Punkte Verloren!\nAktueller Punktestand: %s" %(reward_bank))
            reward_success.append(0)

        elif ((current_performance) > 0.5) and (current_performance< 1.9):
            reward_bank-=1
            reward_per_trial = -1
            reward_amount_per_trial_list.append (reward_per_trial) 
            trial_bank_status.append(reward_bank)
            reward_instr.setColor("red")
            reward_instr.setHeight(0.12)
            reward_instr.setText("1 Punkt Verloren!\nAktueller Punktestand: %s" %(reward_bank))
            reward_success.append(0)                            

        elif ((current_performance)<0.5): #Winkel zwischen 0 und 5 Grad --> 0 Punkte abgezogen
            reward_bank-=0
            reward_per_trial = 0 
            reward_amount_per_trial_list.append (reward_per_trial)
            trial_bank_status.append(reward_bank)
            reward_instr.setColor("white")
            reward_instr.setHeight(0.12)
            reward_instr.setText("0 Punkte verloren!\nAktueller Punktestand: %s" %(reward_bank)) 
            reward_success.append(1)
            print(reward_success)
            grey_image.setAutoDraw(True) 

        reward_bank_list.append (reward_bank)

        # ------Prepare to start Routine "reward_info"-------
        t = 0
        reward_infoClock.reset()  # clock
        frameN = -1
        continueRoutine = True
        routineTimer.add(2.100000)
            
        reward_infoComponents = [reward_instr]
            
        for thisComponent in reward_infoComponents:
            if hasattr(thisComponent, 'status'):
                thisComponent.status = NOT_STARTED
            
        # -------Start Routine "reward_info"-------
        while continueRoutine:
            # get current time
            t = reward_infoClock.getTime()
            frameN = frameN + 1  # number of completed frames (so 0 is the first frame)
                
            # update/draw components on each frame
                
            # *reward_instr* updates
            if t >= 0.0 and reward_instr.status == NOT_STARTED:
                # keep track of start time/frame for later
                reward_instr.tStart = t
                reward_instr.frameNStart = frameN  # exact frame index
                reward_instr.setAutoDraw(True)
            frameRemains = 0.0 + 1.5- win.monitorFramePeriod * 0.75  # most of one frame period left
            if reward_instr.status == STARTED and t >= frameRemains:
                reward_instr.setAutoDraw(False)
                happy_emoji.setAutoDraw(False)
                sad_emoji.setAutoDraw(False)
                grey_image.setAutoDraw(False)
                
                
            # check if all components have finished
            if not continueRoutine:  # a component has requested a forced-end of Routine
                break
            continueRoutine = False  # will revert to True if at least one component still running
            for thisComponent in reward_infoComponents:
                if hasattr(thisComponent, "status") and thisComponent.status != FINISHED:
                    continueRoutine = True
                    break  # at least one component has not yet finished
                
            # check for quit (the Esc key)
            if endExpNow or event.getKeys(keyList=["escape"]):
                acqServer.toggleAcquisition()
                core.quit()
                
            # refresh the screen
            if continueRoutine:  # don't flip if this routine is over or we'll get a blank screen
                win.flip()
            
        # -------Ending Routine "reward_info"-------
        for thisComponent in reward_infoComponents:
            if hasattr(thisComponent, "setAutoDraw"):
                thisComponent.setAutoDraw(False)
        

        # the Routine "reward_info" was not non-slip safe, so reset the non-slip timer
        routineTimer.reset()
            
        # hier auskommentiert, um leere Zeilen im csv-output zu vermeiden
        #thisExp.nextEntry()

    # save experimental data
    savename=('data/'+expInfo['participant']+ expInfo['date'])
    expData={'participant':expInfo['participant'],'joy_x':x_all,'joy_y':y_all,'analog_x':ax_all,'analog_y':ay_all, 'rotate_x':rotate_x_all,'rotate_y':rotate_y_all, 'target_times':target_times_joy, 
    'target_times_all':target_times_all, 'target_times_joy_all':target_times_joy_all, 'reaction_times': reaction_times_all, 'reaction_times_joy':reaction_times_joy_all,
    'trial_times':trial_times, 'trial_times_joy':trial_times_joy, 'sequence_id':seq_id,'reward_id':reward_id, 'reward_order':reward_order_list, 
    'rotation_id':rotation_id,'rotation_angle':rotation_angle,'sequence_times':sequence_times, 'sequence_times_all':sequence_times_all,
    'target_timecourse_all':target_timecourse_all, 'distances_all':distances_all, 'distance_sum_all':distance_sum_all ,'angle_all':angle_all, 
    'jitterlist':jitterlist, 'reward_success':reward_success, 'reward_amount_per_trial_list':reward_amount_per_trial_list, 'center_all':center_all,'euc_distances':euc_distances_all, 'reward_bank':reward_bank_list}
        
    # target_times: fortlaufend, trials_times: beginnt jeden trial bei 0
    # target_times_all: alle target_times

    with open(savename+'_expData'+'.p', 'wb') as fp: 
        pickle.dump(expData, fp)

    ##################################

    #trials.addData('target_times_all', target_times_all)
    [trials.addData('joystick.button_{0}'.format(i), joystick.buttonLogs[i]) for i in joystick.activeButtons if len(joystick.buttonLogs[i])]
    # check responses
    if key_resp_space.keys in ['', [], None]:  # No response was made
        key_resp_space.keys=None
    trials.addData('key_resp_space.keys',key_resp_space.keys)
    if key_resp_space.keys != None:  # we had a response
        trials.addData('key_resp_space.rt', key_resp_space.rt)
    # the Routine "sequence_trial" was not non-slip safe, so reset the non-slip timer
    routineTimer.reset()
    thisExp.nextEntry()


    # Wartezeit für trailnum<1, wenn noch keine reward Info angezeigt wird
    if trialnum<=1:
        # ------Prepare to start Routine "reward_info"-------
        t = 0
        reward_infoClock.reset()  # clock
        frameN = -1
        continueRoutine = True
        routineTimer.add(2.100000)
            
        reward_infoComponents = [reward_instr]
        reward_instr.setText(" ")
            
        for thisComponent in reward_infoComponents:
            if hasattr(thisComponent, 'status'):
                thisComponent.status = NOT_STARTED
            
        # -------Start Routine "reward_info"-------
        while continueRoutine:
            # get current time
            t = reward_infoClock.getTime()
            frameN = frameN + 1  # number of completed frames (so 0 is the first frame)
                
            # update/draw components on each frame
                
            # *reward_instr* updates
            if t >= 0.0 and reward_instr.status == NOT_STARTED:
                # keep track of start time/frame for later
                reward_instr.tStart = t
                reward_instr.frameNStart = frameN  # exact frame index
                reward_instr.setAutoDraw(True)
                grey_image.setAutoDraw(True)
            frameRemains = 0.0 + 1.5- win.monitorFramePeriod * 0.75  # most of one frame period left
            if reward_instr.status == STARTED and t >= frameRemains:
                reward_instr.setAutoDraw(False)
                happy_emoji.setAutoDraw(False)
                grey_image.setAutoDraw(False)
                
                
            # check if all components have finished
            if not continueRoutine:  # a component has requested a forced-end of Routine
                break
            continueRoutine = False  # will revert to True if at least one component still running
            for thisComponent in reward_infoComponents:
                if hasattr(thisComponent, "status") and thisComponent.status != FINISHED:
                    continueRoutine = True
                    break  # at least one component has not yet finished
                
            # check for quit (the Esc key)
            if endExpNow or event.getKeys(keyList=["escape"]):
                core.quit()
                acqServer.toggleAcquisition()
            # refresh the screen
            if continueRoutine:  # don't flip if this routine is over or we'll get a blank screen
                win.flip()
            
        # -------Ending Routine "reward_info"-------
        for thisComponent in reward_infoComponents:
            if hasattr(thisComponent, "setAutoDraw"):
                thisComponent.setAutoDraw(False)
            

        # the Routine "reward_info" was not non-slip safe, so reset the non-slip timer
        routineTimer.reset()


#############################################################################################################################################################        
        
# completed len(trialorderlist) repeats of 'trials'


# ------Prepare to start Routine "end"-------
t = 0
endClock.reset()  # clock
frameN = -1
continueRoutine = True
# update component parameters for each repeat
resp_spacebar_end = event.BuilderKeyResponse()
# keep track of which components have finished
endComponents = [text_end, resp_spacebar_end]
text_end.setText("Vielen Dank f\xfcr Ihre Teilnahme! \nSie haben folgende Punktzahl erzielt: %s" %(reward_bank))
for thisComponent in endComponents:
    if hasattr(thisComponent, 'status'):
        thisComponent.status = NOT_STARTED

# -------Start Routine "end"-------
while continueRoutine:
    # get current time
    t = endClock.getTime()
    frameN = frameN + 1  # number of completed frames (so 0 is the first frame)
    # update/draw components on each frame
        
    # *text_end* updates
    if t >= 0.0 and text_end.status == NOT_STARTED:
        # keep track of start time/frame for later
        text_end.tStart = t
        text_end.frameNStart = frameN  # exact frame index
        text_end.setAutoDraw(True)
        acqServer.toggleAcquisition()
        
    # *resp_spacebar_end* updates
    if t >= 0.0 and resp_spacebar_end.status == NOT_STARTED:
        # keep track of start time/frame for later
        resp_spacebar_end.tStart = t
        resp_spacebar_end.frameNStart = frameN  # exact frame index
        resp_spacebar_end.status = STARTED
        # keyboard checking is just starting
        win.callOnFlip(resp_spacebar_end.clock.reset)  # t=0 on next screen flip
        event.clearEvents(eventType='keyboard')
    if resp_spacebar_end.status == STARTED:
        theseKeys = event.getKeys(keyList=['space'])
            
        # check for quit:
        if "escape" in theseKeys:
            endExpNow = True
        if len(theseKeys) > 0:  # at least one key was pressed
            resp_spacebar_end.keys = theseKeys[-1]  # just the last key pressed
            resp_spacebar_end.rt = resp_spacebar_end.clock.getTime()
            # a response ends the routine
            continueRoutine = False
        
    # check if all components have finished
    if not continueRoutine:  # a component has requested a forced-end of Routine
        break
    continueRoutine = False  # will revert to True if at least one component still running
    for thisComponent in endComponents:
        if hasattr(thisComponent, "status") and thisComponent.status != FINISHED:
            continueRoutine = True
            break  # at least one component has not yet finished
        
    # check for quit (the Esc key)
    if endExpNow or event.getKeys(keyList=["escape"]):
        core.quit() 
        
    # refresh the screen
    if continueRoutine:  # don't flip if this routine is over or we'll get a blank screen
        win.flip()

# -------Ending Routine "end"-------
for thisComponent in endComponents:
    if hasattr(thisComponent, "setAutoDraw"):
        thisComponent.setAutoDraw(False)

# check responses
if resp_spacebar_end.keys in ['', [], None]:  # No response was made
    resp_spacebar_end.keys=None
thisExp.addData('resp_spacebar_end.keys',resp_spacebar_end.keys)
if resp_spacebar_end.keys != None:  # we had a response
    thisExp.addData('resp_spacebar_end.rt', resp_spacebar_end.rt)
thisExp.nextEntry()
# the Routine "end" was not non-slip safe, so reset the non-slip timer
routineTimer.reset()

# these shouldn't be strictly necessary (should auto-save)
thisExp.saveAsWideText(filename+'.csv')
thisExp.saveAsPickle(filename)
logging.flush()
###end data acquisition
acqServer.WaitForAcquisitionEnd()
time.sleep (5) #maybe has to be increased
dataServer.Stop ()
# make sure everything is closed down
thisExp.abort()  # or data files will save again on exit
win.close()
core.quit()
