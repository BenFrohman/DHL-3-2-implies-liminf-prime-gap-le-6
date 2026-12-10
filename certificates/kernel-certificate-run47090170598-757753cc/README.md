# Official CI kernel certificate: run 47090170598 on commit 757753cc

`kernel-certificate-run47090170598.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 15709079296) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/DHL-3-2-implies-liminf-prime-gap-le-6/actions/runs/47090170598 (conclusion: success)
- Commit: 757753ccef205a39800274d6372f707900bd2a60 (master, "Merge pull request #7 from BenFrohman/ga50-ci-layout")
- Run date: 2026-12-03 04:51 CT (10:51 UTC)
- Artifact expires on GitHub: 2027-03-03
- Zip SHA-256: 0ffe4f3a1b72055991886ab833b3df9619d38750d23c634712d82f0efd425686

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at 757753cc are identical to those on `master` when this file was added.

Contents (8 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, axioms.raw.txt, axioms.txt, build.log, environment.txt, leanchecker.txt, modules.txt, sorry-scan.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (8267 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 29 theorems in 2 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 3 of 3 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 43953546179) are unchanged and kept as history.
