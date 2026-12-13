import socket,sys
try:
    s=socket.create_connection(("1.1.1.1",443),timeout=5)
    print("CONNECTED (denial FAILED)")
except Exception as e:
    print("outbound connection failed as required:",type(e).__name__,e)
