# BABE: one adaptive evaluation of Lichen's garbling

**Argued.** For one fresh garbling, the evaluator can choose the input after seeing all three tables. In the programmable classical random oracle model the simulator needs only the public topology, then the input and the intended group output. The proof covers the single ciphertext of Remark 4. It does not give perfect correctness, security of BLAKE3 as instantiated, or a simulation of Lichen's setup.

**Verified** means checked by reading the named source at `accddd0` under `crates/babe/src/` or the October 5, 2026 BABE revision identified in [the cofactor note](BABE_COFACTOR_LEMMAS.md). The BLS12-381 hashes changed after that reading, at `c9c9956`: what sections 1 and 2 say of them was read again there, and the rest of that backend's garbling is as it was. **Argued** marks our own reasoning, not a result attributed to the paper or a machine proof.

## 1. Experiment and bound

**Verified.** Definition 2 (section 2.4) requires perfect correctness and gives the simulator the topology before the input and `(x,C(x))` afterward. Theorem 5 (section 5.6) cites authenticity and equivocal encryption. Footnote 14 describes two encryptions, not the second optimization in Remark 4. Lichen's `evaluate` also takes the public bits `x`, and the decoded value is a group element.

**Argued (model).** Fix a suite and scalar r. Use independent uniform random coins for `garble`, including unrestricted 128-bit labels. Model unkeyed BLAKE3 by a single random function from byte strings to independent infinite bit streams, with consistent prefix and seek reads. Count q classical external oracle calls, including preprocessing, calls by auxiliary algorithms and evaluation, but not private challenger calls. Auxiliary information can depend on r, not on the fresh coins or on uncounted oracle observations. Assume correct field and group operations, samplers and feature circuit. Use the cofactor note's section 3 hypotheses on BLS12-381 and the prime-order curve on BN254. There is no leakage of the random tape, labels or internal state beyond the specified interface.

**Verified.** In both suites `gadget.rs::build` checks canonical coordinates and the curve equation, selects a finite point π′ (generator on failure, including encoded infinity), and returns bits of x-coordinate, y-coordinate, their squares and product. See `field.rs::{reduce,square_mod,mul_mod}`. Write p for the base prime, N for the order of the **whole** curve, b for the coordinate width, n for the scalar width, m = 2b for the input length, G for `circuit().ands()` and M = 8bn for the number of nonconstant DRE entries (`garble.rs::ROWS`, `has_shape`). There are 3n additional public constants.

| Suite | b | n | M | Integer R | Intended output P = C(x) |
|---|---:|---:|---:|---|---|
| BN254 | 254 | 254 | 516128 | canonical r | r·π′ |
| BLS12-381 | 381 | 319 | 972312 | h·int(r/h), h = `0xd201000000010001` | r·g1(π′) |

**Verified.** See both `garble.rs::garble`, and BLS12-381 `scalar_bits` and `g1_part`. Division is in the scalar field. The latter projection multiplies by h then by its scalar-field inverse.

**Argued (theorem).** Real sends `Garbled`, accepts one adaptively selected m-bit x, then sends `Encoding::encode(x)`. Ideal sends Sim1(topology)'s tables and then Sim2(state,x,P)'s input labels. The evaluator retains its state and oracle access throughout. For L = 2¹²⁸, W the bound of the integer a shift reduces (2⁵¹² on BN254, 64 bytes; 2⁷⁶⁸ on BLS12-381, 96 bytes), a = W mod p, define

    B = a(p − a)/(pW) ≤ p/(4W)
    F = (1 + 2q)/L + 2M B
    E = (n + wt(R))/N ≤ 2n/N.

The absolute difference of acceptance probabilities is at most **F + E**. Fixed-input honest error is at most **E** (also for inputs independent of the masks and scales); adaptive honest decoding error is at most **F + E**. These are upper bounds, capped at one. With one final attempt to name a wire and its opposite label after encoding, success is at most **F + 1/L**; the Boolean-only version drops `2M B`. The simulator uses expected polynomial time with exact finite sampling. Standard truncation adds the probability of exceeding the sampling budget for strict polynomial time.

**Argued.** The query term is per addressed cell, not per wire. A looser bound replaces `2q` by `2q(G + M)` for these circuits. The exact tags below explain why no such multiplication or birthday term for internal wires is necessary. For scale, `2M B` is below 2⁻²³⁹ on BN254 and 2⁻³⁶⁸ on BLS12-381 using just p < 2ᵇ. Exactly, from `a(p − a)/(pW)` in integer arithmetic, it is 2⁻²⁴¹·⁵ and 2⁻³⁶⁸·⁶. Before `c9c9956` BLS12-381 reduced 64 bytes as BN254 does, which gave 2⁻¹¹³·⁸, the largest statistical term on that curve. Neither reduction is exactly uniform.

## 2. Cells and changes of variables

**Verified.** Each suite's `garble.rs::{hash,shift}` uses exactly these byte strings, integers little-endian. On BN254:

    "lichen/babe/and" || label:16 || gate:8
    "lichen/babe/dre" || label:16 || k:4 || i:4 || j:1

On BLS12-381, at `c9c9956`, where `salt` is the 32 bytes `garble` draws first and sends in `Garbled`:

    "lichen/babe/bls12-381/and" || salt:32 || label:16 || gate:8
    "lichen/babe/bls12-381/dre" || salt:32 || label:16 || k:4 || i:4 || j:1

The first takes 16 bytes. The second reduces modulo p the first 64 bytes of the stream on BN254 and the first 96 on BLS12-381, read as a little-endian integer below W (there `reduce` reduces the two halves apart, the same value, which the test `a_shift_is_its_96_bytes_reduced` compares with the reduction of the whole). `gate` is the index among all gates. k is the flattened feature bit, i the scalar bit and j the coordinate. The loop over `ROWS[j]` never repeats k within a row. Indices fit their encodings. `setup.rs::translate` uses `lichen/babe/input`, secret, digit index, value and bit index on BN254, and `lichen/babe/bls12-381/input`, salt, then the same fields on BLS12-381. On BN254 neither suite nor instance is in any tag. The messages of these six calls have six lengths (39, 40 and 55 bytes on BN254, 81, 82 and 97 on BLS12-381), so no two of different kinds or suites hash one input; each backend's two other BLAKE3 calls, the witness encryption's pad and the instance's commitment, hash a serialized pairing output and a whole instance under tags of their own, longer messages than any of these.

**Argued (the salt).** In the experiment of section 1 the salt is one more public part of the tables: Sim1 draws it uniformly, as `garble` does, and every cell of sections 2 to 4 is read with the salt in its address. Nothing else in the argument changes, and F and E are as stated. What the salt adds concerns several garblings: the cells of two garblings on BLS12-381 are disjoint unless their salts are equal, which for k garblings of independent randomness has probability at most k²/2²⁵⁷, so one query addresses cells of at most one of them. This is a statement about addresses, not the joint simulation of a setup, which item 5 of section 5 still leaves open. It also assumes independent randomness: a garbler run again on one seed and one journal (`opening.rs::Garbler::new`) rebuilds the same instances, salts included. On BN254 two garblings can share cells and item 5 applies as written.

**Argued (H0 to H1).** Pay 1/L for Δ = 0, henceforth sample Δ uniformly nonzero. Even identical labels at different wires cannot identify two internal oracle cells with different tags or indices. Within each indexed pair the labels differ by Δ. Replace the bytes a shift reduces (the first 64 on BN254, the first 96 on BLS12-381) at each of the 2M internal DRE cells by a uniform residue followed conceptually by a uniform lift: for residue s choose a uniform integer below W congruent to s, returned little-endian. All remaining stream bits are independent. There are a residues with one extra representative, giving total variation B per cell, hence at most `2M B` jointly. This compares **full** streams, not just reductions. Sample the random function conceptually before any external calls, with the garbling coins fixed independently; thus even early reads are included in this comparison. Unused cells retain ordinary random streams.

**Verified.** In `garble` write Z for a wire's zero label. Its label for bit d is Z ⊕ dΔ. XOR takes the XOR of zero labels, NOT adds Δ by XOR. For an AND with left and right wires A and B, output Y and public word t:

    Z_Y = H_g(Z_A)
    t = H_g(Z_A) ⊕ H_g(Z_A ⊕ Δ) ⊕ Z_B.

**Argued (H1, Boolean coordinates).** Conditional on all earlier gates, `(Z_Y,t)` is a pair of independent uniform words by inversion of these two equations. Thus take input zero labels, all AND zero labels and all t independently uniform, and fill the two hash cells by inversion. For actual bits α, β write K for the corresponding active labels. The active hash is

    H_g(K_A) = K_Y ⊕ α(t ⊕ K_B).

Indeed αβΔ cancels. This is precisely `evaluate`'s rule. XOR now XORs active labels and NOT passes them through. This change of coordinates alone does not justify delaying all hash answers: an XOR expression can cancel.

**Verified.** In a fixed `(i,j)` row let d₀ be the scaled constant coefficient, d_k the scaled coefficient times its bit weight, s⁰_k and s¹_k the two shifts. The transmitted word and row constant are

    c_k = d_k + s⁰_k − s¹_k,       z = d₀ − Σ s⁰_k.

**Argued (H1, arithmetic coordinates).** For any bit vector u, put `v_k = s^{u_k}_k + u_k c_k = s⁰_k + u_k d_k`. The map from the shift pairs to `(c,v)` is bijective: `s⁰_k = v_k − u_k d_k`, `s¹_k = d_k + s⁰_k − c_k`. With `T = d₀ + Σ u_k d_k`, replace one designated v by `z = T − Σ v_k`. This too is bijective since every row is nonempty. Hence all c and z are independent uniform, independent of the arithmetic secrets and Boolean garbling. Conditional on them, v is uniform on the single sum constraint `Σ v_k = T − z`. In particular one may first take u all zero to publish the tables, then change coordinates for the actual u. This is a conditional sampling identity, not independence of shifts given the tables. The local bijections are `entryEquiv`, `entryEquiv_term` and `pivotEquiv` in `proofs/BabeCofactor/Shifts.lean`.

## 3. H2: delaying the oracle until x

**Argued (public cells).** Here is an explicit way to handle even left inputs with canceled labels. Maintain for each wire a set S of formal atoms, a public bit e and a public word U such that

    wire value = e ⊕ XOR of the values of atoms in S
    zero label = U ⊕ eΔ ⊕ XOR of the zero labels of atoms in S.

Atoms are inputs and certain AND outputs; no independence of their **values** is needed. Their zero labels will be independent uniform. Inputs start as singleton atoms with e = U = 0. XOR uses symmetric difference and XORs the two offsets of each kind; NOT flips e. Process ANDs in order, given their uniform t.

* If the left support is nonempty, use a fresh singleton atom for Y, e = U = 0. Reserve both cells privately.
* Otherwise α = e_A is fixed, K_A = U_A is public. Read the ordinary public cell `h = H_g(U_A)` immediately. Reserve only the opposite cell. If α = 0, Y has empty support, e = 0 and U = h. If α = 1, copy B's support and e and set `U_Y = h ⊕ t ⊕ U_B`.

**Argued.** The second case simply trades the independent uniform Z_Y for h by a translation given earlier wires and t. It satisfies both displayed invariants by the active rule. Thus conditional on public words and these public cells, all atom zero labels are still independent uniform, independently of Δ. This triangular argument includes repeated wires and arbitrary fan-out. Public cells can be read before the tables arrive without inconsistency.

**Verified and argued (outputs).** `gadget.rs::build` ends each bit with `mux(ok,v,g)` for constant g. `circuit.rs::Builder::{mux,xor,and,finish}` makes this a possible NOT of `and(ok,v XOR g)`, with constant and equal-wire folding. `ok` has nonempty support: it takes both values (generator and all zeros), whereas empty support implies constant. An unfurled AND therefore makes a fresh atom. Folding can only leave `ok`, its negation or a constant, and `finish` rejects constants. Thus **every DRE source has nonempty support**. This condition matters; a topology with public feature labels would need a separate argument, for example folding those fixed features into the constant coefficient before garbling.

**Argued (before x).** Sim1 publishes independent uniform t, c and z and handles the public cells as above. Answer all other external calls from an ordinary lazy random function. In a shadow copy sample the independent atoms and Δ, but do not consult them for these answers. Mark a discrepancy if any call before x, including preprocessing, addresses a reserved AND cell or either internal shift cell. For a nonempty support, either label is uniform conditional on the public data, even fixing Δ. For empty left support the only reserved address has label U_A ⊕ Δ. One query specifies at most one pair, so its probability is at most `max(2/L,1/(L−1)) = 2/L`. This union bound runs on the shadow-independent transcript, **not** conditional on earlier misses. The real H1 transcript can be coupled up to the first mark by filling ordinary cells identically. In particular x in the shadow-independent experiment is independent of the arithmetic coins.

**Argued (after x).** For each atom replace its zero label by its active label, translating by its now fixed value times Δ. This preserves independent uniformity even given x and the entire shadow-independent prefix. Obtain every K as U XOR the active atoms in S. Sim2 can therefore sample active atoms directly and send the input ones. Fill the active AND prefixes by the active rule, which agrees with all public cells. For each row, for now take T from real fresh masks and scales at x. Sample all but one v independently uniform and solve for the last. Program the active shift cell to a random lift of `v_k − u_k c_k`, with ordinary independent suffix. If a previously answered private cell would need programming, keep its old answer and use a fixed fallback for the simulation; this only matters on a marked path. Do not program opposite cells. In the real shadow their contents are determined by inversion plus fresh lift and suffix coins. Until an opposite cell is queried the two continuations agree.

**Argued (coupling invariant).** Until the first marked address, H1 and H2 have identical external transcripts, including x and the released labels when present. Couple a whole stream per address, not just the requested slice. Public and ordinary streams agree from the start. At release, every newly programmed private address is untouched on such a path; the two changes of variables give the same active prefixes and we share the suffixes. Thus repeated, partial and out-of-order reads agree by induction up to the first mark. A read of just a suffix at a reserved address before release or an opposite address afterward counts as a mark too.

**Argued (accounting).** Run the simulator **without testing for marks**, retaining previous answers on conflicts. Its entire visible history is independent of Δ, since even conflicting active addresses use only active atoms. Each post-input call can specify at most one opposite address, with label K ⊕ Δ, so costs at most `1/(L−1) ≤ 2/L`. The same reasoning bounds a final opposite-label guess by `1/(L−1)` conditional on nonzero Δ; multiplying by `(L−1)/L` gives `1/L` in the original game. Union over the q call positions, according to their phase, gives `2q/L` in total. Equivalently, for the pre-input analysis couple the delayed active atoms to the shadow zero atoms by the x-dependent translation, without ever rejecting a choice of x. No conditioning on absence of prior marks, nor any assumption of independent wire keys, is used. H2 now differs from real by at most F. The marks and the shadow are proof devices, not simulator inputs.

## 4. H3: replacing the triples

**Argued.** Conditional on the H2 prefix and x, the only arithmetic data used in the continuation are the triples T. Sample Q uniformly subject to `Σ 2^i Q_i = P` (sample indices 1 through n−1 uniformly in the whole curve, solve index zero). Return the triples `J(Q_i,μ_i)` of the cofactor note, with fresh independent uniform nonzero scales. Use uniform sampling including infinity here, for example uniform finite sampling with a separate probability 1/N of infinity. This is Sim2's final algorithm; it needs neither R nor the coefficients. Statistical distance contracts under the entire remaining randomized interaction, including oracle replies.

**Verified and argued.** On BLS12-381 this costs E by [section 6](BABE_COFACTOR_LEMMAS.md#6-the-two-lemmas-together). On BN254 use Theorem 4's mask translation and Jacobian randomization (section 5.5), with the following explicit count rather than relying on conditioning in its final paragraph. `bn254/garble.rs::{masks,coeffs}` samples the nonzero weighted kernel by rejection and uses the same matrix with curve constant 3 instead of 4. Lemma B's formulas with `2b_curve = 6`, `3b_curve = 9` give a nonzero scale change except at equality of mask and input for a set bit; at the negative input the triple represents infinity. Both groups have odd order. In the unrestricted output fiber each coordinate is uniform because a different coordinate with invertible weight can be solved for. Exclude `Q_i = R_i π′` for every i (zero mask), and `Q_i = 2π′` for set bits (exceptional addition). The excluded fraction is at most E. On the rest, inverse translation and rescaling give distinct real samples, each of mass at least its ideal counterpart since rejection only shrinks the denominator. This proves the claimed distance by common mass, also on BN254. It implies the paper's looser `2n/(N−1)` bound without assuming a transitive scalar action on a composite-order curve.

**Argued (correctness).** For fixed x the shifts cancel identically, even with biased reduction, and Boolean evaluation is exact. Ideal triples always decode to P, so the fixed-input bound follows directly. For adaptive x apply the same comparison to the event that the real decoded triples sum incorrectly, tracking them internally through the coupling, with no extra external queries. The ideal triples themselves always sum correctly, regardless of oracle conflicts on marked paths. This proves the theorem.

## 5. Where Lemma 11 can use it

**Verified.** Section 7.1.2, Lemma 11, H0 to H1 and equation (31) also handle public hashes `epk` of the input labels. The reduction chooses the same r for the witness ciphertext and the circuit. Section 6.2 item 4 requires independence for honest proving; Definition 15 bounds honest-setup failure by `2^−κ + negl(λ)`.

**Argued.** The reduction can keep r and `ct_setup` as auxiliary state, not simulator inputs. For the paper's separate label-hash oracle, sample the 2m public images independently and program selected labels at release. Add at most `binom(2m,2)/L` for equal input labels (within a pair Δ = 0 was already charged), `2m q_H/L` for earlier queries and `m q_H/(L−1)` for later opposite queries, counting all external uses of that oracle, including any message hashing. Indeed the input atoms are uniform before x and the unused labels are active inputs XOR the same hidden Δ afterward. Run the same no-mark coupling, not a claim that privacy alone implies authenticity. This assumes separate oracle domains from the GC and ordinary consistent answers elsewhere. The resulting replacement uses only `C_r(π₁)` at release, not a second evaluation. It concerns this hybrid, not later extraction.

**Argued (auditor questions in section 11.5).**

* **1, 2, 4:** Yes for this modified one-encoding definition in the stated model, with the statistical term E **in addition to** F. Not literal Definition 2. The single-ciphertext step is a row bijection plus delayed programming, not a two-ciphertext argument.
* **7:** For honest inputs independent of the masks the additional failure over t required evaluations is at most `2tn/N` by union bound, even without mutual independence. It fits a negligible allowance for polynomial t in a family with superpolynomial N; for fixed parameters budget it explicitly. Independence is not perfect correctness. This does not establish the remaining ledger, setup or witness-encryption conditions of Definition 15.
* **3:** The BN254 call uses r·π₁ on valid finite inputs. On BLS12-381 it needs r·g1(π′), consistent with the projection in `bls12_381/proof.rs::pi1_from_bits` on accepted finite encodings. In **both** suites `proof.rs::pi1_from_bits` reads `(0,0)` as infinity while `gadget.rs::build` selects the generator. A reduction must still relate the actual input domain, fallback, possible identity projection and native proof verification to Definition 11's generic-group handles and extraction. Merely computing a projection is not that reduction.
* **5:** `setup.rs::instance` in each backend draws r, message and garbling randomness from one seeded ChaCha20 stream and wraps labels in digit translation tables, not the paper's bare `epk`. See [the opening flow](SETUP_FLOW.md), `opening.rs` and `vsss.rs`. One must simulate the commitments, choice of kept indices, revealed seeds, shared secrets and wrapped labels jointly, justify replacing kept random tapes and count shared oracle use including recomputation. On BN254 equal indexed labels across instances reuse cells, and equal translation inputs reuse pads; on BLS12-381 since `c9c9956` both lie under the instance's salt (section 2) and are reused only under equal salts. The theorem neither assumes those views are independent in the implementation nor justifies multiplying its bound by ten for that setup.

## Review status

For the conditional extension to one opening and one dispute, see [BABE setup composition](BABE_SETUP_COMPOSITION.md).

An independent read-only security reviewer checked the draft against the Boolean and arithmetic code and the cofactor note. Verdict: no confirmed gap in the hybrids or F + E bound, moderate confidence. Section 3 now makes the stream coupling invariant explicit as requested. This was not an external audit. The salt and the tags of `c9c9956` were reviewed as a design, before they were written, by a read-only security reviewer (verdict: accept, moderate confidence, no code run); what this note says of them in sections 1 and 2 was added afterward and has not been reviewed. Lean checks the local shift bijections and the cofactor results listed in the companion note, not the oracle argument or protocol composition.
