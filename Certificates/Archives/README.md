# Downloadable proof packages

The [compact proof](Thomson28-proof-2026-12-17.tar.xz) is a self-contained
copy of the conventional proof with the smaller witness set. It includes
the mathematical notes and the programs for the compact route. The
[checkout](../README.md) also contains the separate equilibrium and terminal
audits, the typeset paper and the complete verifier logs.

From this directory, verify the [archive digests](SHA256SUMS), extract
the compact package, and run it using the dependencies in the
[verification guide](../README.md).

~~~sh
sha256sum --quiet -c SHA256SUMS
tar -xJf Thomson28-proof-2026-12-17.tar.xz
cd Thomson28-compact
sha256sum --quiet -c SHA256SUMS
python -B verify.py compact --jobs 12
~~~

The earlier core and research archives record conditional results during
development. The complete compact calculation supersedes both.
