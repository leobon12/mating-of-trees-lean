import MoT.Pf.S19_N5a
import MoT.Pf.S19_N5h
import MoT.Pf.S19_N19_U

/-!
# Node 19.N19.5: the half determines the increments of length

`lemma19_2`, `lemma19_2_one` (one function for all settings and all times) and `lemma19_2_bead`.

These are reductions: they rest on the open statements on the fixed time halves, on the blocks of a half and on the
reading of a bead, and on the statements which those use.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5

open MoT MoT.Sfc MoT.Anc MoT.Pf.S19_N5e MoT.Pf.S19_N5f MoT.Pf.S19_N5g

/-- The quantum contour of the canonical data. -/
abbrev etaZ (γ : ℝ) (z : Z0) : Contour := quantumCurve γ (hZ z) (ξZ z)

/-! ### The data of the canonical space -/

lemma core (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hC0 : Coupled γ (m0 γ) hZ ξZ) :
    ∃ (zm : Z0 × ℝ → ℝ × ℝ) (H : Side → Side → DBead γ 1 × ℝ → ℝ),
      (∀ a b : ℝ, ∀ᵐ z ∂m0 γ, ∀ i, coord i (zm (z, b)) - coord i (zm (z, a)) =
        increment γ (hZ z) (etaZ γ z) i a b) ∧
      (∀ a : ℝ, ∀ᵐ z ∂m0 γ, ∀ᵐ t : ℝ, ∀ i, coord i (zm (z, t)) - coord i (zm (z, a)) =
        increment γ (hZ z) (etaZ γ z) i a t) ∧
      (∀ᵐ z ∂m0 γ, Continuous fun t => zm (z, t)) ∧ (∀ e i, Measurable (H e i)) ∧
      ∀ (a : ℝ) (e : Side), ∃ R : Z0 → RawChain (Dec hWin 1), Measurable R ∧
        (m0 γ).map (fun z => beads γ (R z)) = halfLaw γ ∧
        ∀ᵐ z ∂m0 γ, let η := quantumCurve γ (hZ z) (ξZ z)
          IsHalf γ (hZ z) η a e (R z) ∧
          (∀ n l q V, R z n = some (l, q) → IsComp (onSphere (win (halfImage η a e))) V →
            l = (outward η a e).firstIn V → IsBlock γ (hZ z) (outward η a e) V q →
            beadArea γ (DBead.mk γ q) = volume {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V} ∧
            (∀ v ∈ {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V},
                before γ (beadArea γ) (R z) n ≠ ⊤ ∧
                filledIn γ (hZ z) η a e V v = v - (before γ (beadArea γ) (R z) n).toReal ∧
                  0 < v - (before γ (beadArea γ) (R z) n).toReal ∧
                  ENNReal.ofReal (v - (before γ (beadArea γ) (R z) n).toReal) < beadArea γ (DBead.mk γ q)) ∧
              ∀ᵐ v : ℝ, before γ (beadArea γ) (R z) n < ENNReal.ofReal v →
                ENNReal.ofReal v < before γ (beadArea γ) (R z) n + beadArea γ (DBead.mk γ q) →
                0 < v ∧ pt (η.η (a + e.sign * v)) ∈ V) ∧
          (∀ᵐ v : ℝ, 0 < v → ∃! n, ∃ l q, R z n = some (l, q) ∧
            before γ (beadArea γ) (R z) n < ENNReal.ofReal v ∧
            ENNReal.ofReal v < before γ (beadArea γ) (R z) n + beadArea γ (DBead.mk γ q)) ∧
          ∀ n l q, R z n = some (l, q) → ∀ i, ∀ᵐ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) →
            Dfun γ a e i zm z (R z) n w = H e i (DBead.mk γ q, w) := by
  have hprob := hC0.prob
  obtain ⟨zm, hzm, hzc, hzi, hzf⟩ := length_version hγ hC0
  obtain ⟨H, hHm, hH⟩ := MoT.Pf.S19_N5h.walk_reading γ hγ hC0 hzm hzc hzi
  exact ⟨zm, H, hzf, hzi, hzc, hHm, hH⟩

/-! ### The function on chains -/

/-- The sum of `f` over the beads before the bead `n`. -/
def bef (γ : ℝ) (f : DBead γ 1 → ℝ≥0∞) (r : RawChain (DBead γ 1)) (n : ℕ) : ℝ≥0∞ :=
  ∑' j, if (r j).isSome ∧ lab r j < lab r n then (r j).elim 0 (fun q => f q.2) else 0

lemma bef_map (γ : ℝ) (f : DBead γ 1 → ℝ≥0∞) (r : RawChain (Dec hWin 1)) (n : ℕ) :
    bef γ f (r.map (DBead.mk γ)) n = before γ f r n := by
  unfold bef before
  refine tsum_congr fun j => ?_
  have hlab : ∀ m, lab (r.map (DBead.mk γ)) m = lab r m := fun m => by
    unfold lab RawChain.map
    cases r m <;> rfl
  rw [hlab, hlab]
  cases hj : r j <;> simp [RawChain.map, hj]

/-- The term of the bead `n` at the local time `v` of the half. -/
def term (γ : ℝ) (A B : DBead γ 1 → ℝ≥0∞) (H : DBead γ 1 × ℝ → ℝ) (r : RawChain (DBead γ 1)) (v : ℝ) (n : ℕ) : ℝ :=
  (r n).elim 0 fun q =>
    if bef γ A r n < ENNReal.ofReal v ∧ ENNReal.ofReal v < bef γ A r n + A q.2 then
      H (q.2, v - (bef γ A r n).toReal) - (bef γ B r n).toReal else 0

/-- The reading of the half at the local time `v`. -/
def Gf (γ : ℝ) (A B : DBead γ 1 → ℝ≥0∞) (H : DBead γ 1 × ℝ → ℝ) (r : RawChain (DBead γ 1)) (v : ℝ) : ℝ :=
  (∑' n, ENNReal.ofReal (term γ A B H r v n)).toReal - (∑' n, ENNReal.ofReal (-term γ A B H r v n)).toReal

lemma tsum_same {X : Type} {r s : RawChain X} (E : {n // (r n).isSome} ≃ {n // (s n).isSome}) (g g' : ℕ → ℝ≥0∞)
    (hg : ∀ j, ¬(r j).isSome → g j = 0) (hg' : ∀ j, ¬(s j).isSome → g' j = 0)
    (h : ∀ k : {n // (r n).isSome}, g k.1 = g' (E k).1) : ∑' j, g j = ∑' j, g' j := by
  have h1 : ∑' k : {n // (r n).isSome}, g k.1 = ∑' j, g j :=
    tsum_subtype_eq_of_support_subset (s := {n | (r n).isSome}) fun j hj => by
      by_contra hc
      exact hj (hg j hc)
  have h2 : ∑' k : {n // (s n).isSome}, g' k.1 = ∑' j, g' j :=
    tsum_subtype_eq_of_support_subset (s := {n | (s n).isSome}) fun j hj => by
      by_contra hc
      exact hj (hg' j hc)
  rw [← h1, ← h2, ← E.tsum_eq (fun k => g' k.1)]
  exact tsum_congr h

lemma Gf_same (γ : ℝ) (A B : DBead γ 1 → ℝ≥0∞) (H : DBead γ 1 × ℝ → ℝ) {r s : RawChain (DBead γ 1)}
    (h : SameChain r s) (v : ℝ) : Gf γ A B H r v = Gf γ A B H s v := by
  obtain ⟨E, h1, h2⟩ := h
  have hget : ∀ k : {n // (r n).isSome}, ∃ x y, r k.1 = some x ∧ s (E k).1 = some y ∧ x.2 = y.2 ∧
      lab r k.1 = x.1 ∧ lab s (E k).1 = y.1 := by
    intro k
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 k.2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (E k).2
    have h3 := h1 k
    rw [Option.get_of_eq_some _ hx, Option.get_of_eq_some _ hy] at h3
    refine ⟨x, y, hx, hy, h3, ?_, ?_⟩
    · unfold lab
      rw [hx]
      rfl
    · unfold lab
      rw [hy]
      rfl
  have hlt : ∀ k n : {n // (r n).isSome}, lab r k.1 < lab r n.1 ↔ lab s (E k).1 < lab s (E n).1 := by
    intro k n
    have h3 := h2 k n
    obtain ⟨x, y, hx, hy, -, hlx, hly⟩ := hget k
    obtain ⟨x', y', hx', hy', -, hlx', hly'⟩ := hget n
    rw [Option.get_of_eq_some _ hx, Option.get_of_eq_some _ hy, Option.get_of_eq_some _ hx',
      Option.get_of_eq_some _ hy'] at h3
    rw [hlx, hly, hlx', hly']
    exact h3
  have hbef : ∀ (f : DBead γ 1 → ℝ≥0∞) (n : {n // (r n).isSome}), bef γ f r n.1 = bef γ f s (E n).1 := by
    intro f n
    refine tsum_same E _ _ (fun j hj => if_neg fun hc => hj hc.1) (fun j hj => if_neg fun hc => hj hc.1) fun k => ?_
    obtain ⟨x, y, hx, hy, hxy, -, -⟩ := hget k
    have hiff : ((r k.1).isSome ∧ lab r k.1 < lab r n.1) ↔ ((s (E k).1).isSome ∧ lab s (E k).1 < lab s (E n).1) := by
      simp only [k.2, (E k).2, true_and]
      exact hlt k n
    have hv : (r k.1).elim 0 (fun q => f q.2) = (s (E k).1).elim 0 (fun q => f q.2) := by
      rw [hx, hy]
      show f x.2 = f y.2
      rw [hxy]
    simp only [hiff, hv]
  have hterm : ∀ n : {n // (r n).isSome}, term γ A B H r v n.1 = term γ A B H s v (E n).1 := by
    intro n
    obtain ⟨x, y, hx, hy, hxy, -, -⟩ := hget n
    unfold term
    rw [hbef A n, hbef B n, hx, hy]
    show (if _ ∧ _ < _ + A x.2 then H (x.2, _) - _ else 0) = if _ ∧ _ < _ + A y.2 then H (y.2, _) - _ else 0
    rw [hxy]
  have hnone : ∀ (t : RawChain (DBead γ 1)) n, ¬(t n).isSome → term γ A B H t v n = 0 := by
    intro t n hn
    unfold term
    rw [Option.not_isSome_iff_eq_none.1 hn]
    rfl
  unfold Gf
  congr 2
  · refine tsum_same E _ _ (fun j hj => ?_) (fun j hj => ?_) fun k => by rw [hterm k]
    · rw [hnone r j hj, ENNReal.ofReal_zero]
    · rw [hnone s j hj, ENNReal.ofReal_zero]
  · refine tsum_same E _ _ (fun j hj => ?_) (fun j hj => ?_) fun k => by rw [hterm k]
    · rw [hnone r j hj, neg_zero, ENNReal.ofReal_zero]
    · rw [hnone s j hj, neg_zero, ENNReal.ofReal_zero]

lemma measurable_bef (γ : ℝ) {f : DBead γ 1 → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable fun r => bef γ f r n := by
  refine Measurable.ennreal_tsum fun j => Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_isSome j).inter (measurableSet_lt (measurable_lab j) (measurable_lab n))
  · exact measurable_option_elim (measurable_pi_apply j)
      (ψ := fun p : RawChain (DBead γ 1) × (ℝ × DBead γ 1) => f p.2.2)
      (hf.comp (measurable_snd.comp measurable_snd)) 0

lemma measurable_Gf (γ : ℝ) {A B : DBead γ 1 → ℝ≥0∞} {H : DBead γ 1 × ℝ → ℝ} (hA : Measurable A)
    (hB : Measurable B) (hH : Measurable H) :
    Measurable fun p : RawChain (DBead γ 1) × ℝ => Gf γ A B H p.1 p.2 := by
  have hterm : ∀ n, Measurable fun p : RawChain (DBead γ 1) × ℝ => term γ A B H p.1 p.2 n := by
    intro n
    have hbA : Measurable fun x : (RawChain (DBead γ 1) × ℝ) × (ℝ × DBead γ 1) => bef γ A x.1.1 n :=
      (measurable_bef γ hA n).comp (measurable_fst.comp measurable_fst)
    have hbB : Measurable fun x : (RawChain (DBead γ 1) × ℝ) × (ℝ × DBead γ 1) => bef γ B x.1.1 n :=
      (measurable_bef γ hB n).comp (measurable_fst.comp measurable_fst)
    have hv : Measurable fun x : (RawChain (DBead γ 1) × ℝ) × (ℝ × DBead γ 1) => x.1.2 :=
      measurable_snd.comp measurable_fst
    have hd : Measurable fun x : (RawChain (DBead γ 1) × ℝ) × (ℝ × DBead γ 1) => x.2.2 :=
      measurable_snd.comp measurable_snd
    exact measurable_option_elim ((measurable_pi_apply n).comp measurable_fst)
      (ψ := fun x : (RawChain (DBead γ 1) × ℝ) × (ℝ × DBead γ 1) =>
        if bef γ A x.1.1 n < ENNReal.ofReal x.1.2 ∧ ENNReal.ofReal x.1.2 < bef γ A x.1.1 n + A x.2.2 then
          H (x.2.2, x.1.2 - (bef γ A x.1.1 n).toReal) - (bef γ B x.1.1 n).toReal else 0)
      (Measurable.ite ((measurableSet_lt hbA (ENNReal.measurable_ofReal.comp hv)).inter
          (measurableSet_lt (ENNReal.measurable_ofReal.comp hv) (hbA.add (hA.comp hd))))
        ((hH.comp (hd.prodMk (hv.sub (ENNReal.measurable_toReal.comp hbA)))).sub
          (ENNReal.measurable_toReal.comp hbB)) measurable_const) 0
  exact (ENNReal.measurable_toReal.comp (Measurable.ennreal_tsum fun n =>
    ENNReal.measurable_ofReal.comp (hterm n))).sub
    (ENNReal.measurable_toReal.comp (Measurable.ennreal_tsum fun n =>
      ENNReal.measurable_ofReal.comp (hterm n).neg))

/-- The value at the local time `u`: a limit of averages just after `u`. -/
def g0 (γ u : ℝ) (A B : DBead γ 1 → ℝ≥0∞) (H : DBead γ 1 × ℝ → ℝ) (r : RawChain (DBead γ 1)) : ℝ :=
  liminf (fun k : ℕ => ((k : ℝ) + 1) * ∫ v in Ioc u (u + 1 / ((k : ℝ) + 1)), Gf γ A B H r v) atTop

lemma measurable_g0 (γ u : ℝ) {A B : DBead γ 1 → ℝ≥0∞} {H : DBead γ 1 × ℝ → ℝ} (hA : Measurable A)
    (hB : Measurable B) (hH : Measurable H) : Measurable (g0 γ u A B H) := by
  refine Measurable.liminf fun k => measurable_const.mul ?_
  exact ((measurable_Gf γ hA hB hH).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc u (u + 1 / ((k : ℝ) + 1))))).measurable

/-- The function on chains. -/
def gc (γ u : ℝ) (A B : DBead γ 1 → ℝ≥0∞) (H : DBead γ 1 × ℝ → ℝ) : Chain (DBead γ 1) → ℝ :=
  Quotient.lift (g0 γ u A B H) fun r s h => by
    have h' : Gf γ A B H r = Gf γ A B H s := funext fun v => Gf_same γ A B H h v
    unfold g0
    rw [h']

lemma measurable_gc (γ u : ℝ) {A B : DBead γ 1 → ℝ≥0∞} {H : DBead γ 1 × ℝ → ℝ} (hA : Measurable A)
    (hB : Measurable B) (hH : Measurable H) : Measurable (gc γ u A B H) :=
  fun _ ht => measurable_g0 γ u hA hB hH ht

lemma avg_tendsto {φ : ℝ → ℝ} (hφ : Continuous φ) (u : ℝ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * ∫ v in Ioc u (u + 1 / ((k : ℝ) + 1)), φ v) atTop (𝓝 (φ u)) := by
  have hd : HasDerivAt (fun x => ∫ v in u..x, φ v) (φ u) u := (hφ.integral_hasStrictDerivAt u u).hasDerivAt
  have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k => by
      show (0 : ℝ) < 1 / ((k : ℝ) + 1)
      positivity⟩
  refine (hd.tendsto_slope_zero_right.comp h1).congr fun k => ?_
  have hk : u ≤ u + 1 / ((k : ℝ) + 1) := le_add_of_nonneg_right (by positivity)
  simp only [Function.comp, intervalIntegral.integral_same, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_of_le hk, one_div, inv_inv]

lemma g0_eq (γ u : ℝ) (hu : 0 ≤ u) {A B : DBead γ 1 → ℝ≥0∞} {H : DBead γ 1 × ℝ → ℝ} {r : RawChain (DBead γ 1)}
    {φ : ℝ → ℝ} (hφ : Continuous φ) (h : ∀ᵐ v : ℝ, 0 < v → Gf γ A B H r v = φ v) : g0 γ u A B H r = φ u := by
  unfold g0
  have he : ∀ k : ℕ, ∫ v in Ioc u (u + 1 / ((k : ℝ) + 1)), Gf γ A B H r v =
      ∫ v in Ioc u (u + 1 / ((k : ℝ) + 1)), φ v := fun k =>
    setIntegral_congr_ae measurableSet_Ioc (h.mono fun v hv hmem => hv (lt_of_le_of_lt hu hmem.1))
  simp only [he]
  exact (avg_tendsto hφ u).liminf_eq

/-- The reading of a half is the shifted length. -/
lemma Gf_eq (γ : ℝ) (a : ℝ) (e i : Side) (zm : Z0 × ℝ → ℝ × ℝ) (H : DBead γ 1 × ℝ → ℝ) (z : Z0)
    (r : RawChain (Dec hWin 1))
    (htile : ∀ᵐ v : ℝ, 0 < v → ∃! n, ∃ l q, r n = some (l, q) ∧ before γ (beadArea γ) r n < ENNReal.ofReal v ∧
      ENNReal.ofReal v < before γ (beadArea γ) r n + beadArea γ (DBead.mk γ q))
    (hread : ∀ n l q, r n = some (l, q) → ∀ᵐ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) →
      Dfun γ a e i zm z r n w = H (DBead.mk γ q, w)) :
    ∀ᵐ v : ℝ, 0 < v → Gf γ (beadArea γ) (beadBank γ (e.select i.opp i)) H (r.map (DBead.mk γ)) v =
      coord i (zm (z, a + e.sign * v)) - coord i (zm (z, a)) := by
  have hshift : ∀ n, ∀ᵐ v : ℝ, ∀ l q, r n = some (l, q) → 0 < v - (before γ (beadArea γ) r n).toReal →
      ENNReal.ofReal (v - (before γ (beadArea γ) r n).toReal) < beadArea γ (DBead.mk γ q) →
      Dfun γ a e i zm z r n (v - (before γ (beadArea γ) r n).toReal) =
        H (DBead.mk γ q, v - (before γ (beadArea γ) r n).toReal) := by
    intro n
    cases hn : r n with
    | none => exact Eventually.of_forall fun v l q h => absurd h (by simp)
    | some x =>
      have h := (measurePreserving_sub_right volume (before γ (beadArea γ) r n).toReal).quasiMeasurePreserving.ae
        (hread n x.1 x.2 hn)
      filter_upwards [h] with v hv l q hlq h1 h2
      rw [Option.some.injEq] at hlq
      rw [hlq] at hv
      exact hv h1 h2
  filter_upwards [htile, ae_all_iff.2 hshift] with v ht hs hv
  obtain ⟨n, ⟨l, q, hn, hlo, hhi⟩, huniq⟩ := ht hv
  have htop : before γ (beadArea γ) r n ≠ ⊤ := ne_top_of_lt hlo
  set S := (before γ (beadArea γ) r n).toReal with hS
  have hSo : ENNReal.ofReal S = before γ (beadArea γ) r n := ENNReal.ofReal_toReal htop
  have hw0 : 0 < v - S := by
    rw [← hSo] at hlo
    exact sub_pos.2 (ENNReal.ofReal_lt_ofReal_iff'.1 hlo).1
  have hw : ENNReal.ofReal (v - S) < beadArea γ (DBead.mk γ q) := by
    rw [ENNReal.ofReal_sub _ (by rw [hS]; exact ENNReal.toReal_nonneg), hSo]
    refine ENNReal.sub_lt_of_lt_add ?_ (by rwa [add_comm] at hhi)
    rw [← hSo]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hD := hs n l q hn hw0 hw
  rw [← hS] at hD
  have hmap : ∀ m, (r.map (DBead.mk γ)) m = (r m).map fun p => (p.1, DBead.mk γ p.2) := fun m => rfl
  have hother : ∀ m, m ≠ n → term γ (beadArea γ) (beadBank γ (e.select i.opp i)) H (r.map (DBead.mk γ)) v m = 0 := by
    intro m hm
    unfold term
    rw [hmap]
    cases hrm : r m with
    | none => rfl
    | some x =>
      show (if _ then _ else _) = (0 : ℝ)
      refine if_neg fun hc => hm (huniq m ⟨x.1, x.2, hrm, ?_⟩)
      rwa [bef_map] at hc
  have hn' : term γ (beadArea γ) (beadBank γ (e.select i.opp i)) H (r.map (DBead.mk γ)) v n =
      coord i (zm (z, a + e.sign * v)) - coord i (zm (z, a)) := by
    unfold term
    rw [hmap, hn]
    show (if _ then _ else _) = _
    rw [if_pos (by rw [bef_map]; exact ⟨hlo, hhi⟩), bef_map, bef_map, ← hS, ← hD]
    unfold Dfun
    rw [← hS, add_sub_cancel, add_sub_cancel_right]
  unfold Gf
  rw [tsum_eq_single n (fun m hm => by rw [hother m hm, ENNReal.ofReal_zero]),
    tsum_eq_single n (fun m hm => by rw [hother m hm, neg_zero, ENNReal.ofReal_zero]), hn',
    ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

/-! ### The statements -/

/-- The contour of a coupled setting is proper, onto and passes through balls in order. -/
lemma clock_props (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, (quantumCurve γ (h x) (ξ x)).proper ∧ Function.Surjective (quantumCurve γ (h x) (ξ x)).η ∧
      ∀ s t : ℝ, s < t → ∃ z, ∃ r > 0, (quantumCurve γ (h x) (ξ x)).η ⁻¹' Metric.ball z r ⊆ Ioo s t := by
  have hballs := ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ curveLaw_balls γ hγ)
  filter_upwards [quantum_clock γ hγ P h ξ hC, hballs] with x hx hbx
  obtain ⟨-, hp, hs, -, -, τ, -, -, hξ⟩ := hx
  refine ⟨hp, hs, fun a b hab => ?_⟩
  obtain ⟨z, ρ, hρ, hsub⟩ := hbx.1 (τ.symm a) (τ.symm b) (τ.symm.strictMono hab)
  refine ⟨z, ρ, hρ, fun u hu => ?_⟩
  have h1 : τ.symm u ∈ Ioo (τ.symm a) (τ.symm b) := by
    refine hsub ?_
    show (ξ x).η (τ.symm u) ∈ Metric.ball z ρ
    rw [hξ]
    show (quantumCurve γ (h x) (ξ x)).η (τ (τ.symm u)) ∈ Metric.ball z ρ
    rw [τ.apply_symm_apply]
    exact hu
  exact ⟨τ.symm.lt_iff_lt.1 h1.1, τ.symm.lt_iff_lt.1 h1.2⟩

/-- **Lemma 19.2 with one function** for all coupled settings and all times. -/
theorem lemma19_2_one (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (e : Side) (u : ℝ) (hu : 0 ≤ u) :
    ∃ g : Chain (DBead γ 1) → ℝ × ℝ, Measurable g ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ a : ℝ, ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ r, IsHalf γ (h x) η a e r → ∀ i, coord i (g (beads γ r)) = increment γ (h x) η i a (a + e.sign * u) := by
  by_cases hex : Coupled γ (m0 γ) hZ ξZ
  swap
  · refine ⟨fun _ => 0, measurable_const, fun P h ξ hC => absurd (canonical hγ hC).1 hex⟩
  obtain ⟨zm, H, hzf, -, hzc, hHm, hH⟩ := core γ hγ hex
  have hA := measurable_beadArea hγ
  have hB : ∀ i : Side, Measurable (beadBank γ (e.select i.opp i)) := fun i => measurable_beadBank hγ _
  let g1 : Side → Chain (DBead γ 1) → ℝ := fun i =>
    gc γ u (beadArea γ) (beadBank γ (e.select i.opp i)) (H e i)
  refine ⟨fun c => (g1 .left c, g1 .right c),
    (measurable_gc γ u hA (hB .left) (hHm e .left)).prodMk (measurable_gc γ u hA (hB .right) (hHm e .right)), ?_⟩
  intro Ω _ P h ξ hC a
  refine pull hγ hC (Φ := fun h ξ => ∀ r, IsHalf γ h (quantumCurve γ h ξ) a e r → ∀ i,
    coord i (g1 .left (beads γ r), g1 .right (beads γ r)) =
      increment γ h (quantumCurve γ h ξ) i a (a + e.sign * u)) ?_
  obtain ⟨R, -, -, hR⟩ := hH a e
  filter_upwards [hR, hzc, hzf a (a + e.sign * u), isHalf_new γ hγ hex a e] with z hz hc hf huniq r hr i
  obtain ⟨hhalf, -, htile, hread⟩ := hz
  have hcoord : coord i (g1 .left (beads γ r), g1 .right (beads γ r)) = g1 i (beads γ r) := by
    cases i <;> rfl
  rw [hcoord, huniq r (R z) hr hhalf, ← hf i]
  have hφ : Continuous fun v => coord i (zm (z, a + e.sign * v)) - coord i (zm (z, a)) := by
    exact ((continuous_coord i).comp (hc.comp (continuous_const.add (continuous_const.mul continuous_id)))).sub
      continuous_const
  exact g0_eq γ u hu hφ (Gf_eq γ a e i zm (H e i) z (R z) htile fun n l q hn => hread n l q hn i)
where
  isHalf_new (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ (m0 γ) hZ ξZ) (a : ℝ) (e : Side) :
      ∀ᵐ z ∂m0 γ, ∀ r r', IsHalf γ (hZ z) (quantumCurve γ (hZ z) (ξZ z)) a e r →
        IsHalf γ (hZ z) (quantumCurve γ (hZ z) (ξZ z)) a e r' → beads γ r = beads γ r' :=
    MoT.Pf.S19_N19_U.isHalf_unique γ hγ (m0 γ) hZ ξZ hC a e

/-- **Lemma 19.2.** -/
theorem lemma19_2 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) (e : Side) (u : ℝ) (hu : 0 ≤ u) :
    ∃ g : Chain (DBead γ 1) → ℝ × ℝ, Measurable g ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ r, IsHalf γ (h x) η a e r → ∀ i, coord i (g (beads γ r)) = increment γ (h x) η i a (a + e.sign * u) := by
  obtain ⟨g, hg, hgr⟩ := lemma19_2_one γ hγ e u hu
  exact ⟨g, hg, hgr P h ξ hC a⟩

/-- **Lemma 19.2 for one bead.** -/
theorem lemma19_2_bead {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∃ g : Side → DBead γ 1 × ℝ → ℝ × ℝ, (∀ e, Measurable (g e)) ∧
      ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ (h x) (outward η a e) V p →
          ∀ᵐ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → pt (η.η (a + e.sign * q.1)) ∈ V → pt (η.η (a + e.sign * q.2)) ∈ V →
            ∀ i, increment γ (h x) η i (a + e.sign * q.1) (a + e.sign * q.2) =
              coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.2)) -
                coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.1)) := by
  have hC0 := (canonical hγ hC).1
  obtain ⟨zm, H, -, hzi, -, hHm, hH⟩ := core γ hγ hC0
  refine ⟨fun e d => (H e .left d, H e .right d), fun e => (hHm e .left).prodMk (hHm e .right), fun a e => ?_⟩
  refine pull hγ hC (Φ := fun h ξ => let η := quantumCurve γ h ξ
    ∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ h (outward η a e) V p →
      ∀ᵐ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → pt (η.η (a + e.sign * q.1)) ∈ V → pt (η.η (a + e.sign * q.2)) ∈ V →
        ∀ i, increment γ h η i (a + e.sign * q.1) (a + e.sign * q.2) =
          coord i (H e .left (DBead.mk γ p, filledIn γ h η a e V q.2),
              H e .right (DBead.mk γ p, filledIn γ h η a e V q.2)) -
            coord i (H e .left (DBead.mk γ p, filledIn γ h η a e V q.1),
              H e .right (DBead.mk γ p, filledIn γ h η a e V q.1))) ?_
  obtain ⟨R, -, -, hR⟩ := hH a e
  have hadd := (lemma18_1 γ hγ (m0 γ) hZ ξZ hC0 (fun _ => 0) (fun _ => a) 2).1
  filter_upwards [hR, hzi a, clock_props γ hγ (m0 γ) hZ ξZ hC0, hadd] with z hz hzz hclock hG
  intro η V p hV hp
  obtain ⟨hhalf, hgeo, -, hread⟩ := hz
  obtain ⟨hpr, hsu, hbl⟩ := hclock
  obtain ⟨U, h1, h2⟩ := hhalf
  obtain ⟨n, ⟨hsome, hUn⟩, -⟩ := h2 V hV
  obtain ⟨⟨l, q'⟩, hn⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hcomp, hl, hblk⟩ := h1 n l q' hn
  rw [hUn] at hcomp hl hblk
  have hpole : pole ∉ V := by
    obtain ⟨w0, -, hw0⟩ := hV
    intro hmem
    rw [hw0] at hmem
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hmem
    exact OnePoint.coe_ne_infty w hw
  have hmk : DBead.mk γ p = DBead.mk γ q' := Quot.sound
    (MoT.Pf.S19_N19_U.isBlock_sameDisk hpole
      (MoT.Pf.S19_N19_U.enters_inBlock hpr hsu hbl a e (MoT.Pf.S19_N19_U.trace_inBlock hp)) hp hblk)
  obtain ⟨-, hv, -⟩ := hgeo n l q' V hn hcomp hl hblk
  -- the increments add up at almost every pair of times
  have hmp : ∀ᵐ q : ℝ × ℝ, GoodWalks γ (hZ z) η
      (markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => a) ∪ range ![a + e.sign * q.1, a + e.sign * q.2]) := by
    have h1 := MeasureTheory.QuasiMeasurePreserving.prodMap (qmp_side a e) (qmp_side a e)
    have h2 := ((volume_preserving_finTwoArrow ℝ).symm _).quasiMeasurePreserving
    have h3 := (h2.comp h1).ae hG
    filter_upwards [h3] with q hq
    exact hq
  have hzq : ∀ᵐ v : ℝ, ∀ i, coord i (zm (z, a + e.sign * v)) - coord i (zm (z, a)) =
      increment γ (hZ z) η i a (a + e.sign * v) := (qmp_side a e).ae hzz
  have hz1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hzq
  have hz2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hzq
  -- the reading of the bead at almost every time
  set S := (before γ (beadArea γ) (R z) n).toReal with hS
  have : Countable Side := ⟨⟨fun s => match s with | .left => 0 | .right => 1, fun a b => by
    cases a <;> cases b <;> simp⟩⟩
  have hshift : ∀ᵐ v : ℝ, ∀ i, 0 < v - S → ENNReal.ofReal (v - S) < beadArea γ (DBead.mk γ q') →
      Dfun γ a e i zm z (R z) n (v - S) = H e i (DBead.mk γ q', v - S) := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_sub_right volume S).quasiMeasurePreserving.ae (hread n l q' hn i)
  have hs1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hshift
  have hs2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hshift
  rw [← Measure.volume_eq_prod] at hz1 hz2 hs1 hs2
  filter_upwards [hmp, hz1, hz2, hs1, hs2] with q hg e1 e2 f1 f2 hq1 hq2 hm1 hm2 i
  have key : ∀ t : ℝ, 0 < t → pt (η.η (a + e.sign * t)) ∈ V →
      (∀ i, 0 < t - S → ENNReal.ofReal (t - S) < beadArea γ (DBead.mk γ q') →
        Dfun γ a e i zm z (R z) n (t - S) = H e i (DBead.mk γ q', t - S)) →
      H e i (DBead.mk γ p, filledIn γ (hZ z) η a e V t) =
        coord i (zm (z, a + e.sign * t)) - coord i (zm (z, a)) +
          (before γ (beadBank γ (e.select i.opp i)) (R z) n).toReal := by
    intro t ht hmem hf
    obtain ⟨-, hfill, hw0, hw⟩ := hv t ⟨ht, hmem⟩
    rw [hmk, hfill, ← hf i hw0 hw]
    unfold Dfun
    rw [← hS, add_sub_cancel]
  have hcoord : ∀ w : ℝ, coord i (H e .left (DBead.mk γ p, w), H e .right (DBead.mk γ p, w)) =
      H e i (DBead.mk γ p, w) := fun w => by cases i <;> rfl
  rw [hcoord, hcoord, key q.1 hq1 hm1 f1, key q.2 hq2 hm2 f2]
  have hinc := MoT.Pf.S19_N5a.increment_add hg (s := a) (t := a + e.sign * q.1) (u := a + e.sign * q.2)
    (Or.inl (Or.inr ⟨0, rfl⟩)) (Or.inr ⟨0, rfl⟩) (Or.inr ⟨1, rfl⟩) i
  rw [← e1 i, ← e2 i] at hinc
  linarith

end MoT.Pf.S19_N5
