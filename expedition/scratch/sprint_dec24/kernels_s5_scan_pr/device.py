import ctypes as c
n=c.CDLL('libnvidia-ml.so.1')
h=c.c_void_p()
print('init',n.nvmlInit_v2(),n.nvmlDeviceGetHandleByIndex_v2(0,c.byref(h)))
name=c.create_string_buffer(128)
print(n.nvmlDeviceGetName(h,name,128),name.value)
for key,typ in [('PowerUsage',c.c_uint),('TotalEnergyConsumption',c.c_ulonglong),('MemoryInfo',c.c_ulonglong*3)]:
 v=typ()
 print(key,getattr(n,'nvmlDeviceGet'+key)(h,c.byref(v)),v.value if hasattr(v,'value') else list(v))
n.nvmlShutdown()
import subprocess
subprocess.run(['nvidia-smi','--query-gpu=name,memory.used,memory.reserved,power.draw','--format=csv'])
