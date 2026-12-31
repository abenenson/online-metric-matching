# Signed timestamps

DigiCert and FreeTSA are independent timestamp services. [manifest.txt](manifest.txt) lists the SHA-256 digests of 377 files in this release. Both services issued RFC 3161 timestamps for the digest of this list on 31 December 2026. DigiCert recorded 10:39:39 UTC and FreeTSA recorded 10:39:39.934 UTC. This is evidence that these files existed at that time. README.md and CITATION.cff are not on the list.

From the repository root, check the two signatures with OpenSSL.

```sh
openssl ts -verify -data timestamps/manifest.txt -in timestamps/digicert.tsr -CAfile timestamps/digicert.pem
openssl ts -verify -data timestamps/manifest.txt -in timestamps/freetsa.tsr -CAfile timestamps/freetsa.pem
```

Then compare the files with the list. This command prints `OK` for each file.

```sh
sha256sum -c timestamps/manifest.txt
```

The `.pem` files are the root certificates of the two services. You can compare
them with the copies published by [DigiCert](https://www.digicert.com/kb/digicert-root-certificates.htm)
and [FreeTSA](https://freetsa.org/index_en.php).
