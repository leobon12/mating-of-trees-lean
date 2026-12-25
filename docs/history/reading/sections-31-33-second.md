# Second reading of the new proofs of 31.1 and 33.1

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

## 0. Verdict

| Argument | Result |
|---|---|
| **the reading of Sections 29 to 35 §2.1**, new proof of 31.1 | **HOLDS WITH REPAIR.** The idea and every one of the five steps are right, for all 2 < k < 4. Six places need more words (§2); one of them (B2) is a missing argument, not only a missing detail. All repairs are below, in full |
| **the reading of Sections 29 to 35 §2.2**, 33.1 by rearrangement | **HOLDS.** Three remarks for Lean (§3) |
| **34.1** without 29.2 and §30 | **HOLDS**, full strength (all cuts at once for the arcs) |
| **34.2, 35.2, item 1.19** without 29.2 and §30 | **HOLDS WITH REPAIR.** The mathematics does not need 29.2 or §30. But the reading of Sections 29 to 35's claim that "for each fixed u" is enough **FAILS** for the statements as written, and for 1.19 in our Lean words: `IsLevy` contains `cadlag`. Nodes Z1' and Z2' are **required**, not optional (§4): +1,600 lines in the reading of Sections 29 to 35's own estimate |
| **35.1, item 1.18** without 29.2 and §30 | **HOLDS** |
| 29.2 and 30.1 as statements | They are *not proved* on the new route (only the count by perimeter, F8). None of the 19 items needs them |

**Recommendation:** use both arguments. Put the repairs of §2 into the node texts of B1 to B5 before Lean starts, and move Z1', Z2' to the required list. The new route is then 30 nodes, about 18,800 lines by the reading of Sections 29 to 35's numbers, plus about 300 for the repairs (my guess).

*How it was read.* I read the reading of Sections 29 to 35 first, then derived both arguments again step by step from the text: parts 04, 16, 25, 38, 41 to 43, 45 to 49 (04 without the last part), and the passages of 05, 21, 22, 33 and 40 that are used; of the reading of Sections 11 to 13, the reading of Sections 14 to 16, the reading of Sections 27 and 28 the statements and nodes concerned. Part 44 (30.1) was not checked. Not done: nothing compiled, no Lean; the proofs of 15.4, 19.1, 23.3, 26.1, 28.1 were not checked again, only their statements. Tests: a test file.

---

## 1. What is used, and whether it says exactly this

| Input | What 2.1 needs | Does the statement give it? |
|---|---|---|
| 15.4, through 28.1 | W_{3k/2−2} = W_{k−2} ⊗ W_{k/2}, then W_{k/2} = W_w ⊗ W_{k−2}, with a Borel inverse under the product law | Yes. **The critical weight k/2 occurs for every k**: right of the left wall there is one component, of weight w+k−2 = k/2 exactly. So the critical case of 15.4 cannot be postponed |
| 12.1 | almost surely, for *every* open patch and *every* map continuous there, holomorphic and injective off the trace | Yes, the lemma says it ("In fact …"). The *definition* before it (homeomorphisms) is too weak: Π is not known to be a homeomorphism. the reading of Sections 11 to 13's node 12-R3 and word `LocRem` have the strong form. Only chords are needed, not whole-plane rays |
| 16.2 | – | Not used directly. It enters only through 19.1 |
| 19.1, 23.3 | the half at a *fixed* time is one Borel function 𝓗 of its increments | Yes, only at a fixed time. The passage to T_u is step 1; with 2.a below it is complete. 17.1 is used too (one 𝓗 for all dyadic t) |
| 25.1, 25.2 | the chord is traced by the ancestor-free times; the insertions are kernels given (wedge, chord) | Yes. **25.2 is missing from the reading of Sections 29 to 35's list** |
| 27.3, 27.6 | nodes G2, G3, G4, U3 of the reading of Sections 27 and 28 | Yes. 21.2 and 26.1 enter through them |
| 27.4 | – | Not used |
| 28.1 | the whole decorated wedge is a Borel function of the two sides | Yes, for ρ₁ = ρ₂ = 0 |
| 29.1, 33.1, 33.2, 32.1 | as numbered, on one null set for all disks | Yes |
| `n5_1` | walls miss the opposite ray | Yes: force w+k−4 = k/2−2 = `avoid k`, equality allowed |
| `n4_7`, third part | a field in H^{−s} is determined off a relatively closed set of dimension < 2−2s | Yes. It is **deterministic**, for all closed sets and all fields of the class at once. So no null set depends on the field. s = 1/8: 1+k/8 < 7/4 |

**No circle.** None of these uses 29.2, 30.1, 31.1, 34.x or 35.x. The only place where the *text* goes back is its proof of 33.1 (it cites 29.2); it is replaced by F8 or by the reading of Sections 29 to 35 §2.2.

**Other shortcuts under review.** 31.1 uses only the *statements* of 15.4 and 13.x. It is independent of whether 15.4 is proved by local time or by the text, and of "Section 13 in one wedge". Conversely, if R05B rejects the local time argument, then §14 comes back for 15.4 but not for §§29 to 35.
§14 has no other user: 14.1 to 14.4 and their formulas are cited only in parts 19, 20, 21, 43, 44 (checked by label). With 29.2 and §30 also the reading of Sections 14 to 16's group L goes.

**Parameters.** All relations used were checked in exact fractions at 20,000 values of k in (2,4): weights add up, thin and thick as claimed, all forces > −2, force k/2−2 on the opposite side, dimensions. No failure. k = 8/3 is not special.

---

## 2. The new proof of 31.1, step by step

Notation of the reading of Sections 29 to 35. T = T_u, F the ancestor-free set, Z the Brownian motion of the middle.

### Step 1. The middle restarts: HOLDS WITH REPAIR (2.a, 2.b)

Checked: a record from T after T_n is a record from T_n; T+ε is a.s. no record; σ_n → σ; Z_σ < Z_T strictly in both coordinates; so σ_n = σ for large n. Records accumulate at T by 2.3 (θ > π/2 exactly for k > 2).

**2.a. From "finally equal" to "M_u = 𝓗(Z_{T+·} − Z_T)".** the reading of Sections 29 to 35 passes from the T_n to T without the argument. Repair. Let C_n be the chain of beads with chord after the first record of age ≥ ε seen from T_n, and Zⁿ = Z_{T_n+·} − Z_{T_n}. The law of (C_n, Zⁿ) does not depend on n and C_n = 𝓗_ε(Zⁿ). Let C be the chain after σ, defined by the gaps of the records seen from T. Then C_n = C for large n, and Zⁿ → Z^T locally uniformly. For f bounded Borel and g bounded continuous, E f(C_n)g(Zⁿ) → E f(C)g(Z^T). So (C, Z^T) has the same law as (C_n, Zⁿ), hence C = 𝓗_ε(Z^T) a.s. Take ε = 1/m.

**2.b. The chord of M_u is the rest of the chord of M.** Needed for "M_u with critical chord" and for the curve in step 5; not said in the reading of Sections 29 to 35. Repair. Let F_t be the set of ancestor-free times seen from t.
 (i) F_T = F ∩ [T,∞): an ancestor s < T of a later time is an ancestor of T, against T ∈ F.
 (ii) If σ is a record seen from T, no s ∈ [T,σ) is an ancestor of a time > σ, since Z_s < Z_σ would be needed. So F_{T_n}, F_T and F agree after σ.
By 25.2 at the dyadic times the chord of the half at T_n is traced by F_{T_n}. After σ this is the trace of F, which is the chord of M. The disks after u are the gaps of F after T, with the same roots and sides. So A(M_u, Γ_u) is the pair of shifted forests, and Rec applies to M_u because (M_u, Γ_u) has the law of (M, Γ).

**Remark.** M_u ⊂ D_s needs a line. The open beads of M_u miss η[0,s], because the closed filling of [0,T] is the closure of its interior and the two interiors are disjoint. Each bead contains a point η(v), v > s, and η(v) lies in the closure of D_s; the bead is open and connected, so it lies in D_s.

### Step 2. The triple: HOLDS WITH REPAIR (2.c). **This is the one real hole.**

the reading of Sections 29 to 35 (and node B2) concludes "the same Borel function Ξ of the shifted pair" from "M3 and P5 applied to the shifted processes, whose law is that of Y". Equality of *laws* does not give this. What is needed is an identity on one sample: the path read out of the shifted Y by reading its excursions backwards **is** X_{u+·} − X_u, and not only a copy of it.

**2.c. Repair.** One side; Ỹ = Y_{u+·} − Y_u, X̃ = X_{u+·} − X_u.
 1. *The chain.* The disks disconnected after u and not in M_u are the circle disks with r < u < τ_r(0) and the exteriors with τ_A > u. Their glued lengths are H_r(u); A − x₀ for the exterior in progress (x₀ = −inf_[0,u]X); a for the later ones. In order of disconnection they fill the line of X̃: the disk r fills (X_u − inf_[r,u]X, X_u − X_{r−}). By (vertical) nothing of positive length is left out.
 2. *Independence.* This list 𝓔 (glued lengths, disks, marks) is a function of the marked past of X up to u and of the exterior wedge. So it is independent of the marked X̃, and of the other side.
 3. *No time is lost.* The complement of the glued intervals is null and independent of X̃. So P2 applies: every jump of X̃ lies inside one segment (τ̃_{x−}, τ̃_x), and the durations add up.
 4. *New minima.* The disconnection of an element of 𝓔 ends such a segment. A jump of X̃ is disconnected inside its segment and is no new minimum of Ỹ. Just before the end of a segment Ỹ is at its old minimum plus the glued length, by M3(b). So the elements of 𝓔 are exactly the new minima of Ỹ, with a = glued length and undershoot d = l − a = d_r(u).
 5. *Reading back.* Given 𝓔 the segments of X̃ are independent forward segments of fixed lengths. On each one Ỹ is the backward record, and by M3(c) (reading twice is the identity) the reading map returns the segment itself. There are countably many segments, so one null set.
So Ξ(Ỹ^L, Ỹ^R) = (E^L_u, M_u, E^R_u) a.s.; and Ỹ has the law of Y with its marks. ∎

*Test* (`shift.py`, exact fractions, exterior lengths arbitrary): 2,400 cuts of 400 paths, 3,370 disks in progress, 40,137 segments, 7,322 jumps. The chain, its lengths a and d, d_r(u), and every jump time read back agree exactly. 0 failures.

### Step 3. The map Π: HOLDS WITH REPAIR (2.d)

Checked: at a glued length in the arc of the disk r, both sides give the point visited at τ_r(h'), h' = X_u − x − X_{r−}. The fact "components of the complement of a locally connected continuum shrink" is true, and the reading of Sections 29 to 35's proof by crosscuts is right.

**2.d. Π must be continuous on the closed half-plane without ∞**, not only on ℍ as in node B3: step 4(b) uses boundary points. Repair. Beads can accumulate only at points z of a wall (0 included), because every bead of E has an arc on its wall and the beads shrink. Let z_n → z lie in distinct beads B_n, and take w_n ∈ ∂B_n on the wall. Then w_n → z, |Π(z_n) − Π(w_n)| ≤ diam Π(B_n) → 0, and Π(w_n) → Π(z), as Π is continuous on the closed middle, which contains the walls. The labels stay bounded, so the fact is applied to one continuum η[0,T'] ∪ ℝ ∪ {∞}. A real point off the walls lies in the open bank of one bead.
The closed middle inside Ŝ is the abstract closed chain: the walls are simple and meet each other only in the pinches, in order, so the inclusion is injective and proper.

### Step 4. Π is conformal onto D_s: HOLDS

* **(a)** 12.1 is applied twice. First to S = Π∘ψ on ℍ, where ψ maps ℍ onto the component right of λ̂^L (one component only, see §1); the curve there is SLE_k(−k/2; k−4). Then Π is holomorphic off λ̂^L. It is injective off λ̂^L by the open mapping argument: two overlapping images of open sets would already overlap off the walls. Then to λ̂^L. That Π depends on the sample does no harm, since 12.1 holds for all maps on one null set. *A map that is continuous, but not a homeomorphism, does not break it:* the proof of 12.1 uses continuity only to bound the images of the arcs by chains of segments, and I found no use of injectivity on the trace.
* **(b)** D_s ⊂ V. A point z of D_s in no open component of ℍ∖η is η(v) with v > s, so z is in the closure of M_u, or of a bead. If its preimage were real, then z ∈ η[0,s] ∪ ℝ, by density of the real arcs and continuity (2.d). This is excluded.
* **(c)** Right. D_s is simply connected, so its complement in the sphere is a continuum; p ∈ Σ has a neighbourhood in the open set V, and the complement leaves V (it contains the lower half-plane). Boundary bumping gives a nondegenerate continuum in Σ. Its preimage is in the union of the two walls; one wall contains a relatively open piece of it, hence an arc, of positive length. Almost every point of a wall by length is visited once, after u, and lies in ℍ, so it is not in ∂D_s ⊂ η[0,s] ∪ ℝ. This is 29.1 for the *old* processes; no statement on the cut surface is used, so no circle.

### Step 5. Marks, fields, curve: HOLDS WITH REPAIR (2.e, 2.f)

**2.e. "Π fixes the two marks."** The tip η(s) may be several prime ends of D_s, so "Π(0) = tip" is not enough for φ = g_s^{-1}∘Π to fix 0. Repair, by the curve. Neither η_s nor η̂ is real on an interval of times, since hulls grow strictly. So on a dense open set of times both are in ℍ, and there g_s(φ(η̂)) = Π(η̂) = η(s+·) = g_s(η_s), hence φ(η̂) = η_s up to the change of time. φ is a Möbius map of ℍ, continuous on the closed half-plane with ∞, so φ(η̂) = η_s at all times. At the start this gives φ(0) = 0, at the end φ(∞) = ∞. So φ is a dilation, and the equality of the curves is proved at the same time.

**2.f. Fields.** Π^*h is in H^{−1/8}_loc(ℍ), as h is and Π is *now known to be* conformal on ℍ. The union of the two walls has dimension ≤ 1+k/8 (the second one through the chart ψ, locally bi-Lipschitz). ĥ and Π^*h agree off it, so `n4_7` gives equality. `n4_7` states the regularity for the Gaussian field `paired k w`; for the wedge field one adds "a continuous function on compact sets of ℍ" and "conformal change of chart". Two small lemmas, if the draft of the surfaces or 15.4 does not have them.

**Clock.** The time of the cut chord is that of η, shifted by u: Π carries the contour of the welded middle to that of M_u. This replaces (29.4) at a fixed u.

**Fixed and random times.** The proof is for one fixed u and uses that T_u is a stopping time and Y has stationary increments. It says nothing at a random u. No later statement asks for more (§4).

---

## 3. 33.1 with the stable process only: HOLDS

Re-derived. An independent reason for the statement: X is the workload of a last-in first-out server, r the arrival and τ_r(0) the departure of a customer. This queue is symmetric (quasi-reversible): backwards in time the departures are a Poisson stream and served and remaining work change places. That is 33.1 for compound Poisson input.

* **Each step keeps the law.** The pieces between passages of equal height steps are independent and equally distributed, marks included; r is a stopping time of the *current* path; after n steps exactly the first n jumps of size > ε are done, and their number is preserved. The law after n steps is the same for all n, so the random finite number of steps does no harm.
* **Order reversed.** For a jump r and a.e. t outside its descent, exactly one circle a (or the line) separates them. An older circle has equal heights at both (X stays ≥ X_{a−} on the descent of a, so its infimum does not move). A younger circle that contains only one of them moves nothing across the other. So one step, and only one, changes the order. t inside the descent of r stays after r. Correct.
* **Limit.** Dominated convergence on [0,S]; finitely many jumps above each size. Heights go to l − H with error ≤ l/N, line positions to a − b with error ≤ a/N.
* **Functional identities.** (record, b, δ, H) has one law for all N, with b, δ, H Borel functions of the record. The limit law is the same, so the identities pass to the backward record. Reading twice is the identity.

Remarks for Lean:
1. In M3(b) "l − H" holds for times inside the descent; outside both heights are 0. Modulo l both cases are one formula.
2. The passage times in M3(b) converge only at continuity points y of y ↦ τ_r(y), so a.e. y. This is what the node says.
3. The disks keep their roots; only the word `Side` changes. For the law this is empty, for the geometry it is needed in P3. State it as in M3(d).

*Tests* (`rearr.py`, `law.py`; other jump laws than the reading of Sections 29 to 35's). Largest error of a start time after the rearrangement: 2.8, 0.050, 0.0062 for N = 10, 100, 1000 (12 paths, longest duration 20). Backward against forward record, uniform and two-point jumps, 8 statistics: 10 comparisons with 40,000 to 60,000 samples each. |z| ≤ 2.2, no common sign; the statistics within one comparison are strongly correlated. No misfit seen; this is no proof for the stable process.

---

## 4. What still comes out without 29.2 and §30

**34.1: full strength.** Fixed u: B5 and the Borel reading of (Y^L, Y^R). Arcs at *all* cuts: S3. The point at z is visited at sup{v < r : Y_v < Y_r + z}, on one null set for all disks and a.e. z. Visited before u means in η[0,t(u)]; visited after u, once, in ℍ, means in D. No rational cuts, no clock count.

**34.2 and 35.2: the fixed-time form is weaker than the statements.** 34.2 "gives the two actual increments simultaneously", with a rule at arbitrary cuts; 35.2 speaks of right-continuous processes and of values at jumps. For 1.19 the reading of Sections 29 to 35 §2.3(2) says that "for each fixed u almost surely" is enough. It is not, in two ways:
 1. DMS 1.19 says that the net change *is* a stable Lévy process. A family (L_u) with L_u = Y_u a.s. for each u has the right finite-dimensional laws, but its paths can be changed at one random time without any fixed-time statement noticing.
 2. In our words `IsAsymStable` extends `IsLevy`, which has the field `cadlag`. So "the net length change is `IsAsymStable`" does **not** follow from Z1.

**Repair.** Z1' and Z2' are required:
 * **Z1'** (all u ≥ 0 at once, with finite length up to the tip). The proof in §34 goes through on the new route. I went through it for hidden uses: the upper bound uses Z1 at rational u; (sumd) is about Y alone; the lower bound uses 34.1 at rational u, d_r(u) ≥ d_r(s) for u > s, and the shrinking of the increment hull; lengths come from 3.1. It uses none of (29.1), (29.3), (29.4), nor 30.1.
 * **Z2'** (all zipping times at once). Cut from the origins −n; at each apply Z1'. Two origins agree by B5 for the fixed shift between them, clock included (step 5). Then for all v > 0: literal value X^-_{v−}, right-continuous value X^-_v.
 The two weaker nodes Z1 and Z2 stay as steps. *If* the user or the other group prefers a statement 1.19 "for each u a.s.", or "has the càdlàg version Y", then Z1' and Z2' can be dropped; that must be a decision on the statement, written in DECISIONS.md, not a saving.

**35.1: full strength.** Nothing in S1 to S4 uses 29.2 or §30. "Which list gives the clock" is a remark.

**1.18: full strength.** Upper surface: 31.1. Whole picture: 35.2 for each fixed signed shift, as DMS say ("a given quantum natural time"). DMS *define* quantum natural time by the pair of stable processes (`wedges_final.tex`, l. 1009), so no count by area is needed. t(u) is a Borel function of (h,η) by the perimeters of circle disks (F8). One word is needed in the statement: the constant of time is the same on both sides.

**What is lost:** the count of all disks by *area* (first half of 29.2), the Weyl rule (29.3), and 30.1 with the law seen from a typical natural time. They are numbered statements of the common text. If the shared table promises all statements, mark them "not needed, not proved"; the other group should be told.

---

## 5. Changes to the node texts of the reading of Sections 29 to 35

| Node | Change |
|---|---|
| B1 | add 2.a, 2.b; *uses* also 17.1, 25.2, G2 |
| B2 | replace the last sentence of the proof ("Equality with Ξ: …") by 2.c; *uses* also P2, C5 |
| B3 | Π on the closed half-plane without ∞ (2.d); B3 also states M_u ⊂ D_s |
| B4 | 12.1 in the strong form (`LocRem`); one component right of λ̂^L, weight k/2 |
| B5 | marks and curve by 2.e, before the fields; fields by 2.f |
| M3 | remarks 1 to 3 of §3 |
| Z1', Z2' | required |
| the reading of Sections 29 to 35 verdict, point 7; §2.3(2); §2.4, last sentence | correct accordingly |

**What would still break it:** only a failure of an input: 12.1 in its strong form for the two chords, 15.4 at the critical weight, or 28.1 with its Borel inverse. All three are also needed for items 1.2, 1.4 and 1.16.
