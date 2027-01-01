# Quantum PCP research notes

**17 PDFs · 535 pages · 15 QPCP discussions**  
27 December 2026 – 1 January 2027

These reports study how quantum verifiers read a witness, enforce a computation and preserve a gap between acceptance and rejection. They are unreviewed research contributions to the [Quantum PCP project](https://qpcpconjecture.github.io/qpcp-proofs/). The conjecture remains open.

Each title opens the exact PDF cited in the linked discussion. Discussion links go directly to the relevant note or reply.

[Readout and Bell tests](#readout-and-bell-tests) · [Pins and repeated measurements](#pins-and-repeated-measurements) · [Local checks and classical certificates](#local-checks-and-classical-certificates) · [Circuit clocks and transport](#circuit-clocks-and-transport) · [Graph walks and qubit exchange](#graph-walks-and-qubit-exchange) · [SHA-256 hashes](#sha-256-hashes)

## Readout and Bell tests

| Report | Main finding | Discussion |
|---|---|---|
| [Hidden noise and low-energy subspaces](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/17675d4689a3f7ae3bdcf96d0b27f50919a0eab2/Readout.pdf)<br><sub>Readout.pdf · 10 pages</sub> | Under the stated erasure and history assumptions, one auxiliary state gives a low-energy subspace of dimension 2<sup>B</sup> for B physical readout bits. The energy bound holds for every superposition in that subspace. | [#407](https://github.com/qpcpconjecture/qpcp-proofs/discussions/407#discussioncomment-20804560) |
| [The cost of reusing two quantum readout chains](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Readout-chains.pdf)<br><sub>Readout-chains.pdf · 28 pages</sub> | For two readout chains paired by an expander, keeping the average check width bounded at small fixed error requires linearly many extra qubits when the decoder cannot use the control values. | [#529](https://github.com/qpcpconjecture/qpcp-proofs/discussions/529#discussioncomment-20914760) |
| [One moving qubit per line](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/One-sweep.pdf)<br><sub>One-sweep.pdf · 30 pages</sub> | A verifier with one moving qubit per line uses 26 settings to test a full register of Bell pairs. For line lengths n = 6m + 2 with m ≥ 1, the rejection gap is at least 1/312. | [#657](https://github.com/qpcpconjecture/qpcp-proofs/discussions/657) |
| [What one spare qubit buys](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/One-spare.pdf)<br><sub>One-spare.pdf · 40 pages</sub> | In a fixed-order, parity-preserving sweep with exact Pauli targets, reducing the number of requested addresses from n to n − 1 lowers the optimal average phase cost from order √n to order log n. | [#655](https://github.com/qpcpconjecture/qpcp-proofs/discussions/655#discussioncomment-20926653) |

## Pins and repeated measurements

| Report | Main finding | Discussion |
|---|---|---|
| [The first allowed pin failure](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/17675d4689a3f7ae3bdcf96d0b27f50919a0eab2/Band.pdf)<br><sub>Band.pdf · 11 pages</sub> | With one encoding failure allowed among 16,384 copies, the best joint input makes a low score about 783 times as likely as the best separable input. Both probabilities remain extremely small. | [#411](https://github.com/qpcpconjecture/qpcp-proofs/discussions/411#discussioncomment-20857246) |
| [One pinned input changes the optimum](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/f91f9a2cab83e1650a0f268542aa700e331c64a3/One-pinned-input.pdf)<br><sub>One-pinned-input.pdf · 6 pages</sub> | Fixing one input changes the optimum in a two-wire verifier. Two selector bits per term and two data qubits still suffice to reproduce the minimum, even when the classical program varies. | [#489](https://github.com/qpcpconjecture/qpcp-proofs/discussions/489#discussioncomment-20977826) |
| [How many moves does majority need?](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/f91f9a2cab83e1650a0f268542aa700e331c64a3/Permutation-move-counts.pdf)<br><sub>Permutation-move-counts.pdf · 3 pages</sub> | For both calibrated examples, an exact sum in the given basis needs at least 2<sup>9075</sup> − 1 permutation terms. Counting nonzero entries in one row gives this bound even without commutation. | [#489](https://github.com/qpcpconjecture/qpcp-proofs/discussions/489#discussioncomment-20977826) |

## Local checks and classical certificates

| Report | Main finding | Discussion |
|---|---|---|
| [Bounded degree for the three-option verifier](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/17675d4689a3f7ae3bdcf96d0b27f50919a0eab2/Review446.pdf)<br><sub>Review446.pdf · 7 pages</sub> | The original three-option verifier puts the full check weight on each of two data sites. Under the stated menu and tester assumptions, the degree-nine repair works with a normalization factor of 1 + 36k in place of 1 + 96k. | [#446](https://github.com/qpcpconjecture/qpcp-proofs/discussions/446#discussioncomment-20788215) |
| [Exact values and promised decisions](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Exact-values.pdf)<br><sub>Exact-values.pdf · 36 pages</sub> | For a family of path tests, it is easy to decide which side of the promise holds even as the algebraic degree of the exact optimum grows. The report also derives a sharp bound for weighted paths. | [#530](https://github.com/qpcpconjecture/qpcp-proofs/discussions/530#discussioncomment-20949081) |
| [Short certificates for Pauli checks](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Pauli-certificates.pdf)<br><sub>Pauli-certificates.pdf · 60 pages</sub> | For signed Pauli checks, a short classical certificate describes a state whose rejection is at most 1.635 times the minimum. This yields a polynomial-time certificate check for the three-qubit promise gap of 0.10 versus 0.165. | [#531](https://github.com/qpcpconjecture/qpcp-proofs/discussions/531#discussioncomment-20937819) |
| [How much can a sign record keep?](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Binary-records.pdf)<br><sub>Binary-records.pdf · 56 pages</sub> | A classical record of compatible signs retains at least 54.6% of the best quantum score when each row uses one Pauli word and touches at most one exterior qubit. | [#573](https://github.com/qpcpconjecture/qpcp-proofs/discussions/573#discussioncomment-20937854) |

## Circuit clocks and transport

| Report | Main finding | Discussion |
|---|---|---|
| [What standalone clock checks can buy](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Clock-prices.pdf)<br><sub>Clock-prices.pdf · 34 pages</sub> | The report optimizes the weights of replacement swap checks in a nine-step circuit and tests a triangular prism. In the growing family studied, the best excess energy falls as 1/n³. | [#529](https://github.com/qpcpconjecture/qpcp-proofs/discussions/529#discussioncomment-20929997) |
| [Optimal prices for a quantum clock](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Optimal-clock-prices.pdf)<br><sub>Optimal-clock-prices.pdf · 40 pages</sub> | Giving each endpoint weight 1 and each step weight √2 before normalization achieves at least 99.9004% of the best minimum energy for every ideal clock length and every pair of nonzero allowed endpoint spaces. | [#668](https://github.com/qpcpconjecture/qpcp-proofs/discussions/668) |
| [Where the instruction sits](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Swap-chain.pdf)<br><sub>Swap-chain.pdf · 52 pages</sub> | After encoding, moving a gate along the swap chain changes its minimum energy. At the benchmark weight, the largest separation occurs about 78% of the way along a long chain. | [#412](https://github.com/qpcpconjecture/qpcp-proofs/discussions/412#discussioncomment-20937871) |

## Graph walks and qubit exchange

| Report | Main finding | Discussion |
|---|---|---|
| [Two shear walks on a square](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Shear-walks.pdf)<br><sub>Shear-walks.pdf · 30 pages</sub> | Fourier estimates give the expansion bounds for S153 and S177. On the affine square graph, an average of walks of at most five moves cuts the norm of every mean-zero vector by at least half. | [#661](https://github.com/qpcpconjecture/qpcp-proofs/discussions/661) |
| [Exchange bounds for qubit graphs](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Qubit-exchange.pdf)<br><sub>Qubit-exchange.pdf · 44 pages</sub> | The signed exchange comparison in S175 holds with factor (3n − 2)/(n + 2), sharp for even n. The report also derives the exact spectral gap for a path of qubits. | [#662](https://github.com/qpcpconjecture/qpcp-proofs/discussions/662) |
| [Sparse quantum cuts](https://github.com/nareshgoud274/qpcp-proofs-contrib/blob/0bc636c118132e55f77519ef75cbbc784b0fd7eb/Sparse-quantum-cuts.pdf)<br><sub>Sparse-quantum-cuts.pdf · 48 pages</sub> | A reweighted subgraph with O(n log⁵(2n)/ε²) edges preserves both classical graph energies and qubit exchange energies within relative error ε, simultaneously for all signals and quantum states. | [#665](https://github.com/qpcpconjecture/qpcp-proofs/discussions/665) |

## SHA-256 hashes

To verify the PDFs, save the block below as `SHA256SUMS.txt` in the directory containing the downloaded files. Run `sha256sum -c SHA256SUMS.txt` on Linux or `shasum -a 256 -c SHA256SUMS.txt` on macOS.

```text
d96b5bc2d63a05175b1fd23b32b8057ae081994777af4cabeeefaab9233446b9  Band.pdf
107ce36acac1a8d1f0a4cd02c271131f1ae1ec7dcd7754aa925b78597edeef5a  Binary-records.pdf
c5681646316fc69a1a4b98af6f2d8a1fe599c4ed4cacb049f44d8b6ac75f047c  Clock-prices.pdf
c683efa4a29512f66559186f8c7a9ea06006630d6f8b45b4d2e0163870d4badd  Exact-values.pdf
c2ec34d5f12871f551cf95f1d816f442c9cf3b5a6afcf8dc7caf4a347a12dd0d  One-pinned-input.pdf
09507002d016517c3954bb7ab4c5dd46f0c00d4d412dd220a5cfab34adbdfb98  One-spare.pdf
6f3e47db921f14d3dc51c2430d62e65951090ee179c60c78819b92430b0d5dec  One-sweep.pdf
85891b74f75d510a6b7d926b5c6606010fb1ae0bdeec0d8764a11ba4114da66f  Optimal-clock-prices.pdf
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
