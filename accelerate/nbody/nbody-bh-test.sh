#!/bin/bash

futhark run nbody-bh.fut < data/nbody-acc-t0.in > 1.txt
futhark run nbody-bh-generic.fut < data/nbody-acc-t0.in > 2.txt

if diff 1.txt 2.txt > /dev/null; then
    echo "Files are the same."
else
    echo "ERROR: Files are different."
fi

rm 1.txt 2.txt
