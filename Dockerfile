# SPDX-License-Identifier: Apache-2.0
# Minimal clean-room environment for building and gating CertiFFI (and OSWitness / IsaWitness).
FROM ubuntu:24.04

RUN apt-get update && apt-get install -y --no-install-recommends \
    binutils \
    ca-certificates \
    clang \
    curl \
    dpkg-dev \
    gcc \
    libc6-dev \
    git \
    patch \
    python3 \
    strace \
    && rm -rf /var/lib/apt/lists/*

RUN useradd -m -s /bin/bash builder
USER builder
WORKDIR /home/builder

RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
ENV PATH="/home/builder/.elan/bin:${PATH}"

WORKDIR /home/builder/CertiFFI
