FROM quay.io/pypa/manylinux2014_x86_64

# Install tools
RUN yum install -y openssl-devel
RUN yum install -y gcc gcc-c++ kernel-devel make
RUN yum install -y git cmake
RUN yum install -y vim

RUN mkdir -p  [REDACTED_SECRET:unix_home_path]
WORKDIR [REDACTED_SECRET:unix_home_path]

# Get mimalloc
RUN git clone https://github.com/microsoft/mimalloc -b dev3
RUN mkdir -p mimalloc/out/release
RUN mkdir -p mimalloc/out/debug

# Build mimalloc debug
WORKDIR [REDACTED_SECRET:unix_home_path]/mimalloc/out/debug
RUN cmake ../.. -DMI_DEBUG_FULL=ON
RUN make -j
RUN make test

CMD ["/bin/sh"]