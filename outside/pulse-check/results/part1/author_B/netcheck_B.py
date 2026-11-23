import socket
try:
    s=socket.create_connection(("1.1.1.1",53),timeout=3)
    print("CONNECTED (unexpected)")
except Exception as e:
    print("outbound denied:",type(e).__name__,e)
