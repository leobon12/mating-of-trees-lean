# Frozen statements

> **Working paper of 24 December 2026.** The statements frozen before the proofs, with hashes of files which are now only in the history; the check of today is in `frozen/`. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../SCOPE.md) and [`OPEN.md`](../../OPEN.md).

A statement is frozen when both groups have compared it with the text and agree. From then on nobody changes the
statement, or a definition it uses, without the procedure in rule 3 of [`WHO-DOES-WHAT.md`](WHO-DOES-WHAT.md). The body
stays `sorry` until the proof is there; the proof does not change the file of the statement.

The files named below as `drafts/MoT/...` were removed from the tree on 24 December 2026, when all proofs were in `MoT/`; they are in the
history, last in commit 93fa4f6.

| Statements | Files | SHA-256 | Frozen | Read by |
|---|---|---|---|---|
| 1.1, 1.2, 1.3; items 1.6, 1.7, 1.8 | `drafts/MoT/TopDefs.lean` | `3c3726ad870a51ef65a9f61e8180551608ce522bc75892e972d824b5d3fcb29d` | 24 December 2026 | author and one reader of group L; two readers of group A |
| | `drafts/MoT/TopStatements.lean` | `f108720f10a477afb848fec044508d62b196aadc194fdac1cbcb4e4338a3dc2d` | | |
| words for Brownian levels, Poisson measures, records, ladder times | `drafts/MoT/LevBasic.lean` | `517a0d091ade2550600d06d6fdc80a35702ce4f68872e78ccf1ee1cb10df8e37` | 24 December 2026 | author and one reader of group L; one reader of group A |
|  | `drafts/MoT/LevCone.lean` | `30879bfe4b8134008d8f194726e4e2f689ad88d90bafa28c8bf0e97e209830e2` |  |  |
|  | `drafts/MoT/LevDrift.lean` | `98ad2f090deb4d52a0dffeb8ef1c03c0f73fcd3d24b1f496477db5bb90141234` |  |  |
|  | `drafts/MoT/LevGood.lean` | `87ffd4d84efbd47bfa535c9e5cb30b7bdffbd2e25a2d3589f42a1c88b67bcad2` |  |  |
|  | `drafts/MoT/LevLadder.lean` | `17eb6a76dbc2d337723088663c779d6ed5fec1a04cd996a5fa7fb6e090fc3106` |  |  |
|  | `drafts/MoT/LevRecord.lean` | `4722fb7f0b1fb156897d1529fb3c784023780805edd63b37760cc0fdefb71fce` |  |  |
|  | `drafts/MoT/LevRegen.lean` | `78b8054d57708e34645f442af4d68fc166d8dac7ffd7c9150aa6450e3300b5d8` |  |  |
|  | `drafts/MoT/LevTree.lean` | `6935e1552eff266ac15b4f592b528b414db3daea0e3146a6bf1610ced54ae86e` |  |  |
| words for surfaces, laws of wedges, beads, cones, spheres, chains, fans | `drafts/MoT/SrfBase.lean` | `0e9a20d685a7523960f1cf38bb2013ac37c597d7aba7a43c7197fdaaae6f42bc` | 24 December 2026 | the same |
|  | `drafts/MoT/SrfChain.lean` | `3a2a470fb28891e38b42e3f516ddcf78a2540be0aad457bb6ae592d98a5381f1` |  |  |
|  | `drafts/MoT/SrfCut.lean` | `c7aa0b3e464a61c084afea232106559e7ee511b752247da9074a0c23adc9bfd6` |  |  |
|  | `drafts/MoT/SrfFan.lean` | `fb7e3f95665479628c76a125a13025996fe302309382ea7ea4f2e522b115e87e` |  |  |
|  | `drafts/MoT/SrfGroup.lean` | `8367409b8cdf9b3c8280ae6a4a5bfcd12d8802442dafa11742baec8aa02a7d20` |  |  |
|  | `drafts/MoT/SrfLaws.lean` | `7a8ae0bf719b58013454886d2dc2a10bddc7248228e6bb27e211177a30ff43a8` |  |  |
|  | `drafts/MoT/SrfMeas.lean` | `fa80fe0d791e619fac91f6f3b3f579fcb4a882fe901150c9d1d98e9283e5dcc8` |  |  |
|  | `drafts/MoT/SrfPoisson.lean` | `9fa0d70dfbb43aac8f0e455f347b56bbdca5902c136cb759d3ad1310ba205ea4` |  |  |
|  | `drafts/MoT/SrfRad.lean` | `f280277d0f3b83b0e8467f29b2f1afa74dfc7e41e609386c9836b459001760ff` |  |  |
| items 1.1 to 1.5 | `drafts/MoT/Item11.lean` | `049cd92a0d6f93dd923a42aa330d7bad50553430fff6b74aac84bafbcde03efe` | 24 December 2026 | the same |
|  | `drafts/MoT/Item12.lean` | `7497f21ec71c5cd812ac039e95e2a95d6cf9e4e64ab6ff32c830d047044155ac` |  |  |
|  | `drafts/MoT/Item13.lean` | `f0a79221409bf7ab557345c90dcafe4021e49eb1d26f06720e25081a8174ed83` |  |  |
|  | `drafts/MoT/Item14.lean` | `4a9a1be9d4143224ae59a53a83487d4be51c84a274fd97e22be47a83ead0be22` |  |  |
|  | `drafts/MoT/Item15.lean` | `819562b8919d3089137c295f02ad881b12f4f727378dc00e37c3e4168da86411` |  |  |
| space-filling curve, quotient sphere, tree data, inverse; items 1.9 to 1.12 (`SfcItems`) | `drafts/MoT/SfcCurve.lean` | `075719535d18a7b86bad13b63fdf2710f3b44fde436557abaee9b3485364b2b5` | 24 December 2026 | author and two readings of group A |
|  | `drafts/MoT/SfcCone.lean` | `214aef11f4b5e0db6efc42b649c0ff8bc8d23d57fb538cfcd0ede623b76448e3` |  |  |
|  | `drafts/MoT/SfcTree.lean` | `9550fa7ed9915b0e4dc345ca4fcbc2d31e2a9a559b3ab896ed65776f60b015bc` |  |  |
|  | `drafts/MoT/SfcLength.lean` | `df07e5aee0d5c5a664f1000aca8b10b6cd4e1bbe5c7d8a53131cd4c3026bdd3d` |  |  |
|  | `drafts/MoT/SfcSides.lean` | `54270471f95bec099b38c3a0988c00ddd33f65b53d758f7320b5414479213d9b` |  |  |
|  | `drafts/MoT/SfcInverse.lean` | `ca77067bcc9aef232c4b38f12eec20459562f5172eaa2ddb113e32eedf3382c7` |  |  |
|  | `drafts/MoT/SfcItems.lean` | `4cc52e6dae49a1c07aa893d5fc09ef203fa9dd416258d1e366c07237bffa6b88` |  |  |

1.2 is stated for every nondegenerate horizontal segment at an interior height, not only for maximal ones (accepted by
both groups, 24 December). The files move out of `drafts/` when the build files are there, without a change.

`LevOpen.lean`, `SrfOpen.lean`, `SfcOpen.lean` and `ForOpen.lean` are statements to prove about these words; they are not frozen and may
be repaired by their owner. The bodies `sorry` in the frozen files are closed in other files: the proof of 1.1, of the equality of
surfaces with marks, of the two halves of 4.1 and of the laws of the fan is there.
