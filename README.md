# Quantum PCP research notes

**18 reports · 549 pages · 16 QPCP discussions**  
27 December 2026 – 2 January 2027

**[Download the consolidated research PDF](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/a1a56574bdb77dbeeaf5eb2fc11092c5eadd6c08/Quantum-PCP-consolidated.pdf)** · 562 pages · 2 January 2027

The volume contains the first 17 reports. The later [report on overlapping binary tests](#local-checks-and-classical-certificates) covers discussion #699 separately. Use the contents on page 4 to open a report or its file record. Pages 11–27 link to the discussions, Lean proofs and reproduction archives and give all 51 original SHA-256 hashes. The PDF also embeds the 17 Lean sources and their shared checksum list. Page 10 explains how to verify the files.

**Consolidated PDF SHA-256**  
`3c1ff401608e2bcca1d80dc190ce88cfd3d105003cf270c6d3076559fbd9b765`

These reports study how quantum verifiers read a witness, enforce a computation and preserve a gap between acceptance and rejection. They are unreviewed research contributions to the [Quantum PCP project](https://qpcpconjecture.github.io/qpcp-proofs/). The conjecture remains open.

Each title opens the PDF cited in the linked discussion. **Lean** opens its standalone proof source. **ZIP** downloads the complete reproduction package for that report.

[Readout and Bell tests](#readout-and-bell-tests) · [Pins and repeated measurements](#pins-and-repeated-measurements) · [Local checks and classical certificates](#local-checks-and-classical-certificates) · [Circuit clocks and transport](#circuit-clocks-and-transport) · [Graph walks and qubit exchange](#graph-walks-and-qubit-exchange) · [Lean proofs and reproduction](#lean-proofs-and-reproduction) · [SHA-256 hashes](#sha-256-hashes)

## Readout and Bell tests

| Report | Main finding | Discussion |
|---|---|---|
| [Hidden noise and low-energy subspaces](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/17675d4689a3f7ae3bdcf96d0b27f50919a0eab2/Readout.pdf)<br><sub>Readout.pdf · 10 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/Readout407.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Readout-reproduction.zip) | Under the stated erasure and history assumptions, one auxiliary state gives a low-energy subspace of dimension 2<sup>B</sup> for B physical readout bits. The energy bound holds for every superposition in that subspace. | [#407](https://github.com/qpcpconjecture/qpcp-proofs/discussions/407#discussioncomment-20804560) |
| [The cost of reusing two quantum readout chains](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Readout-chains.pdf)<br><sub>Readout-chains.pdf · 28 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/ReadoutChains.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Readout-chains-reproduction.zip) | For two readout chains paired by an expander, keeping the average check width bounded at small fixed error requires linearly many extra qubits when the decoder cannot use the control values. | [#529](https://github.com/qpcpconjecture/qpcp-proofs/discussions/529#discussioncomment-20914760) |
| [One moving qubit per line](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/One-sweep.pdf)<br><sub>One-sweep.pdf · 30 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/SweepTest.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/One-sweep-reproduction.zip) | A verifier with one moving qubit per line uses 26 settings to test a full register of Bell pairs. For line lengths n = 6m + 2 with m ≥ 1, the rejection gap is at least 1/312. | [#657](https://github.com/qpcpconjecture/qpcp-proofs/discussions/657) |
| [What one spare qubit buys](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/One-spare.pdf)<br><sub>One-spare.pdf · 40 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/Access.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/One-spare-reproduction.zip) | In a fixed-order, parity-preserving sweep with exact Pauli targets, reducing the number of requested addresses from n to n − 1 lowers the optimal average phase cost from order √n to order log n. | [#655](https://github.com/qpcpconjecture/qpcp-proofs/discussions/655#discussioncomment-20926653) |

## Pins and repeated measurements

| Report | Main finding | Discussion |
|---|---|---|
| [The first allowed pin failure](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/17675d4689a3f7ae3bdcf96d0b27f50919a0eab2/Band.pdf)<br><sub>Band.pdf · 11 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/Band411.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Band-reproduction.zip) | With one encoding failure allowed among 16,384 copies, the best joint input makes a low score about 783 times as likely as the best separable input. Both probabilities remain extremely small. | [#411](https://github.com/qpcpconjecture/qpcp-proofs/discussions/411#discussioncomment-20857246) |
| [One pinned input changes the optimum](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/f91f9a2cab83e1650a0f268542aa700e331c64a3/One-pinned-input.pdf)<br><sub>One-pinned-input.pdf · 6 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/Majority489.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/One-pinned-input-reproduction.zip) | Fixing one input changes the optimum in a two-wire verifier. Two selector bits per term and two data qubits still suffice to reproduce the minimum, even when the classical program varies. | [#489](https://github.com/qpcpconjecture/qpcp-proofs/discussions/489#discussioncomment-20977826) |
| [How many moves does majority need?](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/f91f9a2cab83e1650a0f268542aa700e331c64a3/Permutation-move-counts.pdf)<br><sub>Permutation-move-counts.pdf · 3 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/MajorityDensity.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Permutation-move-counts-reproduction.zip) | For both calibrated examples, an exact sum in the given basis needs at least 2<sup>9075</sup> − 1 permutation terms. Counting nonzero entries in one row gives this bound even without commutation. | [#489](https://github.com/qpcpconjecture/qpcp-proofs/discussions/489#discussioncomment-20977826) |

## Local checks and classical certificates

| Report | Main finding | Discussion |
|---|---|---|
| [Bounded degree for the three-option verifier](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/17675d4689a3f7ae3bdcf96d0b27f50919a0eab2/Review446.pdf)<br><sub>Review446.pdf · 7 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/Verifier446.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Review446-reproduction.zip) | The original three-option verifier puts the full check weight on each of two data sites. Under the stated menu and tester assumptions, the degree-nine repair works with a normalization factor of 1 + 36k in place of 1 + 96k. | [#446](https://github.com/qpcpconjecture/qpcp-proofs/discussions/446#discussioncomment-20788215) |
| [Exact values and promised decisions](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Exact-values.pdf)<br><sub>Exact-values.pdf · 36 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/StageTest.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Exact-values-reproduction.zip) | For a family of path tests, it is easy to decide which side of the promise holds even as the algebraic degree of the exact optimum grows. The report also derives a sharp bound for weighted paths. | [#530](https://github.com/qpcpconjecture/qpcp-proofs/discussions/530#discussioncomment-20949081) |
| [Short certificates for Pauli checks](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Pauli-certificates.pdf)<br><sub>Pauli-certificates.pdf · 60 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/PauliCertificates.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Pauli-certificates-reproduction.zip) | For signed Pauli checks, a short classical certificate describes a state whose rejection is at most 1.635 times the minimum. This yields a polynomial-time certificate check for the three-qubit promise gap of 0.10 versus 0.165. | [#531](https://github.com/qpcpconjecture/qpcp-proofs/discussions/531#discussioncomment-20937819) |
| [How much can a sign record keep?](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Binary-records.pdf)<br><sub>Binary-records.pdf · 56 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/BinaryRecords.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Binary-records-reproduction.zip) | A classical record of compatible signs retains at least 54.6% of the best quantum score when each row uses one Pauli word and touches at most one exterior qubit. | [#573](https://github.com/qpcpconjecture/qpcp-proofs/discussions/573#discussioncomment-20937854) |
| [Two exterior qubits suffice for NP-hardness](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/89a3f4bc175f51e3ad012bee216b0e641c1386a4/Overlapping-binary-tests.pdf)<br><sub>Overlapping-binary-tests.pdf · 14 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/e5a17795174d663cc952941d294c987c984c793d/lean/Overlap699.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/e5a17795174d663cc952941d294c987c984c793d/reproducibility/Overlapping-binary-tests-reproduction.zip) | At the 2/3 versus 1/3 acceptance thresholds, two exterior qubits per check suffice for NP-hardness. With a diagonal sign average, the problem is PromiseNP-complete even though high scores can require extensive entanglement. | [#699](https://github.com/qpcpconjecture/qpcp-proofs/discussions/699#discussioncomment-21013814) |

## Circuit clocks and transport

| Report | Main finding | Discussion |
|---|---|---|
| [What standalone clock checks can buy](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Clock-prices.pdf)<br><sub>Clock-prices.pdf · 34 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/Prism.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Clock-prices-reproduction.zip) | The report optimizes the weights of replacement swap checks in a nine-step circuit and tests a triangular prism. In the growing family studied, the best excess energy falls as 1/n³. | [#529](https://github.com/qpcpconjecture/qpcp-proofs/discussions/529#discussioncomment-20929997) |
| [Optimal prices for a quantum clock](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Optimal-clock-prices.pdf)<br><sub>Optimal-clock-prices.pdf · 40 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/ClockPrices.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Optimal-clock-prices-reproduction.zip) | Giving each endpoint weight 1 and each step weight √2 before normalization achieves at least 99.9004% of the best minimum energy for every ideal clock length and every pair of nonzero allowed endpoint spaces. | [#668](https://github.com/qpcpconjecture/qpcp-proofs/discussions/668) |
| [Where the instruction sits](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Swap-chain.pdf)<br><sub>Swap-chain.pdf · 52 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/ScoreOrbit.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Swap-chain-reproduction.zip) | After encoding, moving a gate along the swap chain changes its minimum energy. At the benchmark weight, the largest separation occurs about 78% of the way along a long chain. | [#412](https://github.com/qpcpconjecture/qpcp-proofs/discussions/412#discussioncomment-20937871) |

## Graph walks and qubit exchange

| Report | Main finding | Discussion |
|---|---|---|
| [Two shear walks on a square](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Shear-walks.pdf)<br><sub>Shear-walks.pdf · 30 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/ShearExpansion.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Shear-walks-reproduction.zip) | Fourier estimates give the expansion bounds for S153 and S177. On the affine square graph, an average of walks of at most five moves cuts the norm of every mean-zero vector by at least half. | [#661](https://github.com/qpcpconjecture/qpcp-proofs/discussions/661) |
| [Exchange bounds for qubit graphs](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Qubit-exchange.pdf)<br><sub>Qubit-exchange.pdf · 44 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/QubitExchange.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Qubit-exchange-reproduction.zip) | The signed exchange comparison in S175 holds with factor (3n − 2)/(n + 2), sharp for even n. The report also derives the exact spectral gap for a path of qubits. | [#662](https://github.com/qpcpconjecture/qpcp-proofs/discussions/662) |
| [Sparse quantum cuts](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Sparse-quantum-cuts.pdf)<br><sub>Sparse-quantum-cuts.pdf · 48 pages</sub><br>[Lean](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/032afdc6f34186741b3fe862e4370795ac69bd8b/lean/SparseTransfer.lean) · [ZIP](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/032afdc6f34186741b3fe862e4370795ac69bd8b/reproducibility/Sparse-quantum-cuts-reproduction.zip) | A reweighted subgraph with O(n log⁵(2n)/ε²) edges preserves both classical graph energies and qubit exchange energies within relative error ε, simultaneously for all signals and quantum states. | [#665](https://github.com/qpcpconjecture/qpcp-proofs/discussions/665) |

## Lean proofs and reproduction

All 18 standalone files compiled with **Lean 4.36.0** and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and passed kernel replay. The proofs cover specific statements under the hypotheses in each source. Some arguments, including connections to physical circuits, remain in the papers. These are independent checks without project certification.

**Reproduce a report.** Download its ZIP, extract it and open the enclosed README. Each archive includes the PDF, report source, Lean files, dependency versions, replay transcript, calculation scripts, reference outputs and an internal `SHA256SUMS` file. All 18 numerical drivers passed from clean extractions with Python 3.12.16 and NumPy 2.3.5.

1. In the extracted report directory, check the original files with `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` before rebuilding.
2. Run `python3 -I -B reproduce.py` from that directory to repeat the numerical checks.
3. To check a standalone proof, use its own clean Lean environment with the pinned Mathlib and the current directory on `LEAN_PATH`. In `formal/`, run the commands below with the module name from the table. Compile reports separately because some share declarations.

```sh
lean -o Majority489.olean Majority489.lean
leanchecker --verbose Majority489
```

### Formal coverage by report

| Report | Standalone file | What Lean checks |
|---|---|---|
| Hidden noise and low-energy subspaces | `Readout407.lean` | Weighted averaging, erasure conditions and superpositions of trial states. |
| The cost of reusing two quantum readout chains | `ReadoutChains.lean` | Finite retention, noise, expansion and packing bounds. The channel construction is analytical. |
| One moving qubit per line | `SweepTest.lean` | Edge selection, injectivity and the energy and phase estimates for the Bell test. |
| What one spare qubit buys | `Access.lean` | Counting bounds for the allowed Pauli targets. The reduction from physical gates is a written argument. |
| The first allowed pin failure | `Band411.lean` | Coefficient recurrences, separable bounds and the first change in the optimal ratio. |
| One pinned input changes the optimum | `Majority489.lean` | The commuting-move obstruction for the real threshold matrix with unequal diagonal variances. |
| How many moves does majority need? | `MajorityDensity.lean` | The coefficient recurrence and permutation count given the normalized entry formula. The circuit derivation is analytical. |
| Bounded degree for the three-option verifier | `Verifier446.lean` | The degree and normalization estimates for the three-option repair under its stated assumptions. |
| Exact values and promised decisions | `StageTest.lean` | Path spectra and degree bounds. The complexity conclusions and weighted extremizers use written proofs. |
| Short certificates for Pauli checks | `PauliCertificates.lean` | The approximation and certificate bounds for abstract real involutions. The complex Pauli interpretation is analytical. |
| How much can a sign record keep? | `BinaryRecords.lean` | Variational, coefficient and score bounds, including the arithmetic for the 54.6% guarantee. |
| Two exterior qubits suffice for NP-hardness | `Overlap699.lean` | The parity calculation, the two-string certificate inequality and the numerical thresholds. The operator and complexity arguments are in the paper. |
| What standalone clock checks can buy | `Prism.lean` | Finite matrix games, interval bounds and pricing estimates under the stated physical reductions. |
| Optimal prices for a quantum clock | `ClockPrices.lean` | Reduction to endpoint planes and the sharp guarantee for the fixed pricing rule. |
| Where the instruction sits | `ScoreOrbit.lean` | Moment comparisons, energy estimates and the limiting position of maximum separation. |
| Two shear walks on a square | `ShearExpansion.lean` | The two shear estimates and contraction of the short walk. |
| Exchange bounds for qubit graphs | `QubitExchange.lean` | The path gap, signed comparison inequalities and equality cases for even sizes. |
| Sparse quantum cuts | `SparseTransfer.lean` | The scalar sparsification argument, transfer bounds and the weighted qubit sparsifier. |

The proof for *How many moves does majority need?* was added for this release. It proves the count given the normalized entry formula. The supplement derives that formula from the measurement.

## SHA-256 hashes

[Download SHA256SUMS.txt](https://raw.githubusercontent.com/nareshgoud274/qpcp-proofs-contrib/e5a17795174d663cc952941d294c987c984c793d/SHA256SUMS.txt) for the 54 files across all 18 reports. The consolidated volume has its own checksum above. From the root of the `research-notes` branch, run `sha256sum -c SHA256SUMS.txt` on Linux or `shasum -a 256 -c SHA256SUMS.txt` on macOS. The paths below match the branch layout.

### PDF reports

```text
d96b5bc2d63a05175b1fd23b32b8057ae081994777af4cabeeefaab9233446b9  Band.pdf
107ce36acac1a8d1f0a4cd02c271131f1ae1ec7dcd7754aa925b78597edeef5a  Binary-records.pdf
c5681646316fc69a1a4b98af6f2d8a1fe599c4ed4cacb049f44d8b6ac75f047c  Clock-prices.pdf
c683efa4a29512f66559186f8c7a9ea06006630d6f8b45b4d2e0163870d4badd  Exact-values.pdf
c2ec34d5f12871f551cf95f1d816f442c9cf3b5a6afcf8dc7caf4a347a12dd0d  One-pinned-input.pdf
09507002d016517c3954bb7ab4c5dd46f0c00d4d412dd220a5cfab34adbdfb98  One-spare.pdf
6f3e47db921f14d3dc51c2430d62e65951090ee179c60c78819b92430b0d5dec  One-sweep.pdf
85891b74f75d510a6b7d926b5c6606010fb1ae0bdeec0d8764a11ba4114da66f  Optimal-clock-prices.pdf
7a9e05aac49b427e9da0ba2dccad384ba85bf50c8273e2370d93135f7cbf238b  Overlapping-binary-tests.pdf
3d903b88a968938705e212efcf74dc1bd0e1ec746020a5b7523447f0162817be  Pauli-certificates.pdf
09d5cf81cf503ba2aa6a8d8cf7a89ebb49604958bc4448c115fdfc466f9c3a69  Permutation-move-counts.pdf
b4b1e84e9bd46580c21b2a32e1fef560d87fcd6c46ff9f797ef027e2ed196d8b  Qubit-exchange.pdf
282596a0b02973fb6ae0d05465fc04079c795e833a5d7a69d3e4082e86a524fe  Readout-chains.pdf
cbc18b2f02d8a9cdbf803178ec527b61419c3e73e89511af1f57454056097ad4  Readout.pdf
ec56ecd89ec7907a8dc49feba572ab0880fdcb9825a4a5b4d3ecfeb116d821c8  Review446.pdf
ae66869af70dde6763c4e8465698736ad275f8ffbfd3344bfe4c21b21cb333f6  Shear-walks.pdf
416886e324e6cf16732541d2057e37818269e0631f892eebd35bb96cbcfb09c4  Sparse-quantum-cuts.pdf
63a79e494bf894e6d71915b9408ba3d73d8eba9ae5fd036f2fdf665fc5e99b2b  Swap-chain.pdf
```

### Standalone Lean proofs

```text
0dc6ee0b38a5d4c38b450b8096efb9e72966a311a6c67b1f3766b485132a0be7  lean/Access.lean
39d7b356f5c49bed876af696be9b4e93189741a98f9b1fd3e98f5f806b193cbe  lean/Band411.lean
b4300f8e8724e2e43ac854416c920aac71a8c7ff93631c3a574f5b86b03da91f  lean/BinaryRecords.lean
9b2a96e5709fd4e1d4fabe7d626019860e7ee898c9bc4bdf6ef0c6bef1f82add  lean/ClockPrices.lean
edf4bacc0d38867ec28fc981cd342277651cfb3add8ee5fdb0d493900dd0ebbc  lean/Majority489.lean
76f6ab40baa8c77dad5d8e9863e73b0905f47bbe158f0d05d0fd0eacb6e88742  lean/MajorityDensity.lean
7cd97b7460ea64a5d3971eea872e80e8ef845fd64a7c90195c63000e6b7d0785  lean/Overlap699.lean
bac61292405b70df4bbf4fbed01904e6b92daeee3ca182396617b1800c144e25  lean/PauliCertificates.lean
d7a67ef62675c5fb95f53db8e4d8cf1c38e1f4e27d6cb222c99e5b45512d65f2  lean/Prism.lean
88f01153ad7214387eec4739eccb4c13b4c9eb74c882d28a90905e30684a389c  lean/QubitExchange.lean
250347522d3e7b3ece3bc38d76320cf5e10a74265a22f1b6df7a0c8373451902  lean/Readout407.lean
138f03997c2d67a85d479e15bc50169dd09555e069b98e643a3eea18d06184bf  lean/ReadoutChains.lean
d6e198063ce58fd670b149213d30ce0f7a9719bd64abf56d371c45a9ce3f8e55  lean/ScoreOrbit.lean
0dc99cb9fc307d1b6959786c08e285fd9918fdc973f7f988994f64964b609c34  lean/ShearExpansion.lean
cd4e4cc68d273eb640d40fa7cf8957c56574eba8629e6ee3d77f09cec1d56d63  lean/SparseTransfer.lean
4c384b01098d4405f6b8eb1601e9cbc01adf2754d4c50cbde32959877ceaecb0  lean/StageTest.lean
b29381db91cb1c07529a0df0771ccfcab2c190bd52d55d5b61d298c11e92488e  lean/SweepTest.lean
9e86f4380050d076e7283f2b3eaa4b3cbb625ae3e28c424251f2af2c828ea9b5  lean/Verifier446.lean
```

### Reproduction archives

```text
8a22c87c8cff3ce6ad34f10c30ab3eddc188971d41c99a54de6ca92b91ad8495  reproducibility/Band-reproduction.zip
3e799dc36a24816acc3a6ab39685ad6403743f4e8d521d47d95041e323f57499  reproducibility/Binary-records-reproduction.zip
12a4d7cf91a968bab0ea39630b1a169cf567c1dc6cfd555fbb6de5e16dbd93c5  reproducibility/Clock-prices-reproduction.zip
cdde471cfa07bbee0a4f75077dd19675530b3671fcc96e9a59fcc4d944da095a  reproducibility/Exact-values-reproduction.zip
25eeeb8516a7d04b34ebcc45673fa2ecd82604d4c96628a87e84611a18008413  reproducibility/One-pinned-input-reproduction.zip
1a7450dddaee65a2b2d7bad4ac1b3edf05904c4b0246c2ea0d86b7b396f967af  reproducibility/One-spare-reproduction.zip
acb3ea5e53cac921963abf1f2853deb7b802adb6dcd3edf07c011e669f39fb7b  reproducibility/One-sweep-reproduction.zip
1b2d9e3a971f8bf97bc96427b8b37b67f0bc9839ec928e2dd9be3948bd2a03b5  reproducibility/Optimal-clock-prices-reproduction.zip
c3f23ad79cb781c845cf5ba225c5df0116bcee68339801daadff86f6b4c32a40  reproducibility/Overlapping-binary-tests-reproduction.zip
c5475705abc02b779c8ef7553455185d543d17725e8211f916fb1eeac300f853  reproducibility/Pauli-certificates-reproduction.zip
d60d8e9c6762b1f04bedd259960f692077f579adddfc1f2ebdff4e5364454d54  reproducibility/Permutation-move-counts-reproduction.zip
0dd613620146592aedef864c127988a168840cdd392a4659e4d934593f51f2b7  reproducibility/Qubit-exchange-reproduction.zip
0d16400bf3ccb975eb0e32c2639c7f71124b755ece3d15713f12b284a9ce901c  reproducibility/Readout-chains-reproduction.zip
9713048e9facb82d50466254d9ec4c32d5919041e47ab4266970e2237941559b  reproducibility/Readout-reproduction.zip
0a18060d160f80a82a06f230b629a67fe53a335573ddbe6d76abdbea7f2ac731  reproducibility/Review446-reproduction.zip
d12cfd35fe5ed37a418a9983b5f0afd5a37b61f69c7f48e5df8f95b227de3d74  reproducibility/Shear-walks-reproduction.zip
e06cab503b991a47d3c6f540bd371db964b18b24d10265741015452fc00c836e  reproducibility/Sparse-quantum-cuts-reproduction.zip
77059fad2934f23127864b63be4b6dd1b3f08fcbdfdbfb03437d61815f5054d3  reproducibility/Swap-chain-reproduction.zip
```
