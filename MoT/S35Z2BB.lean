import MoT.S34J1F
import MoT.Sk33Join

/-!
# Piece 35.Z2b, part B: the marks of the code of a figure

Almost surely for every figure: `mark_off`: a mark off the downward jumps is the junk value `default`; `mark_read`: every mark is read by the normal
form of part A (`A`, `N` are the set and the map of `exists_nf`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35Z2B

open MoT.For MoT.Zip MoT.S34J1 MoT.Sk33 MoT.Sk35

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-! ## The law of the forests -/

theorem forest_law (hγ : Range γ) (H : Full γ P h c F) (e : Side) : HasLawOn P (F e) (forestLaw γ e.opp) := by
  have := H.prob
  have hch := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  cases e with
  | left =>
    refine HasLawOn.trans' H.law (g := fun q => q.2.1) ⟨(measurable_fst.comp measurable_snd).aemeasurable, ?_⟩
    refine (Measure.map_map measurable_fst measurable_snd).symm.trans ?_
    rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  | right =>
    refine HasLawOn.trans' H.law (g := fun q => q.2.2) ⟨(measurable_snd.comp measurable_snd).aemeasurable, ?_⟩
    refine (Measure.map_map measurable_snd measurable_snd).symm.trans ?_
    rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

theorem ae_cadlag (hγ : Range γ) (H : Full γ P h c F) : ∀ᵐ ω ∂P, ∀ e, IsCadlag (F e ω).path := by
  refine ae_all_iff.2 fun e => ?_
  filter_upwards [HasLawOn.ae (forest_law hγ H e) (For.ae_good hγ)] with ω hω using hω.1.cadlag

/-! ## The words of the code -/

omit [MeasurableSpace Ω] in
theorem code_eq (ω : Ω) (e : Side) : (figOf h c F ω).code e = sideCode γ (h ω, c ω) e (F e ω) := by
  cases e <;> rfl

omit [MeasurableSpace Ω] in
theorem path_pos (ω : Ω) (e : Side) (u : ℝ≥0) : ((figOf h c F ω).code e).path u = netPath γ (h ω, c ω) e u := by
  rw [code_eq]; unfold sideCode; simp

omit [MeasurableSpace Ω] in
theorem mark_pos (ω : Ω) (e : Side) (u : ℝ≥0) : ((figOf h c F ω).code e).mark u = markAt γ (h ω, c ω) e u := by
  rw [code_eq]; unfold sideCode; simp

omit [MeasurableSpace Ω] in
theorem path_neg (ω : Ω) (e : Side) {t : ℝ} (ht : t < 0) :
    ((figOf h c F ω).code e).path t = Function.leftLim (F e ω).path (-t).toNNReal := by
  rw [code_eq]; exact ite_eq_right (not_le.2 ht)

omit [MeasurableSpace Ω] in
theorem mark_neg (ω : Ω) (e : Side) {t : ℝ} (ht : t < 0) : ((figOf h c F ω).code e).mark t = (F e ω).disk (-t).toNNReal := by
  rw [code_eq]; exact ite_eq_right (not_le.2 ht)

/-! ## The disks are in `A` -/

/-- `S34J1.chord_nice` for any invariant Borel set of fields which carries the disks. -/
theorem chord_in (hγ : Range γ) (H : Setting γ P h c) {A : Set HField} (a1 : MeasurableSet A) (b1 : ∀ᵐ f ∂diskField γ 2, f ∈ A)
    (b2 : ∀ᵐ f ∂diskSeed γ, f ∈ A) (a4 : ∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A)
    (a5 : ∀ c f, IGBlueprint.shift f c ∈ A ↔ f ∈ A) :
    ∀ᵐ ω ∂P, ∀ e U b, IsBubble (capOf (c ω)) e U b →
      bubbleField γ (h ω) b ∈ A ∨ RDisk.mk γ (bubbleField γ (h ω) b) = default := by
  have := H.prob
  have h1 : ∀ᵐ ω ∂P, ∀ e, (∀ r, plainBeads γ r = For.exterior γ e (one (h ω, c ω)) → ∀ i, (r i).isSome → fieldAt r i ∈ A) ∧
      ∀ v, diskSet γ A a4 ((forestOf γ (h ω, c ω) e).disk v) ∨ (forestOf γ (h ω, c ω) e).disk v = default := by
    refine ae_all_iff.2 fun e => ?_
    refine HasLawOn.ae (side_law hγ H e) (p := fun q => (∀ r, plainBeads γ r = q.1 → ∀ i, (r i).isSome → fieldAt r i ∈ A) ∧
      ∀ v, diskSet γ A a4 (q.2.disk v) ∨ q.2.disk v = default) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (wedge_ae hγ a1 a4 b1), Measure.quasiMeasurePreserving_snd.ae (forest_ae hγ e a1 a4 a5 b2)]
      with q hq1 hq2
    exact ⟨hq1, hq2⟩
  have hD : ∀ g, diskSet γ A a4 (RDisk.mk γ g) ↔ g ∈ A := fun g => Iff.rfl
  filter_upwards [h1, ext_list hγ H, MoT.S33J1.chord_match hγ H] with ω k1 k2 k3 e U b hb
  obtain ⟨⟨d, hd⟩, hd'⟩ := k2 e
  obtain ⟨j1, j2, j3⟩ := k3 e
  have M := j3 d hd
  by_cases hop : b.op = ⊥
  · obtain ⟨v, hv, hc⟩ := (M.all U b hb).1 hop
    obtain ⟨U₀, b₀, hb₀, -, hc₀, hmk, -⟩ := M.circle v hv
    obtain rfl := j2 U U₀ b b₀ hb hb₀ (hc.trans hc₀.symm)
    have e1 := (j1 U b b₀ hb hb₀).1
    rcases (k1 e).2 v with h2 | h2
    · rw [← hmk, ← e1] at h2; exact Or.inl ((hD _).1 h2)
    · rw [← hmk, ← e1] at h2; exact Or.inr h2
  · obtain ⟨i, hi, hc⟩ := (M.all U b hb).2 hop
    obtain ⟨U₀, b₀, hb₀, -, hc₀, hmk, -⟩ := M.bead i hi
    obtain rfl := j2 U U₀ b b₀ hb hb₀ (hc.trans hc₀.symm)
    have e1 := (j1 U b b₀ hb hb₀).1
    have h2 := (k1 e).1 d.out (hd' d hd) i hi
    rw [← hD, ← hmk, ← e1] at h2
    exact Or.inl ((hD _).1 h2)

/-- **Every mark is read by the normal form.** -/
theorem mark_read (hγ : Range γ) (H : Full γ P h c F) {A : Set HField} {N : RDisk γ → HField} (a1 : MeasurableSet A)
    (b1 : ∀ᵐ f ∂diskField γ 2, f ∈ A) (b2 : ∀ᵐ f ∂diskSeed γ, f ∈ A)
    (a4 : ∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A) (a5 : ∀ c f, IGBlueprint.shift f c ∈ A ↔ f ∈ A)
    (n1 : ∀ g ∈ A, RDisk.mk γ (N (RDisk.mk γ g)) = RDisk.mk γ g) (n2 : RDisk.mk γ (N default) = default) :
    ∀ᵐ ω ∂P, ∀ e t, RDisk.mk γ (N (((figOf h c F ω).code e).mark t)) = ((figOf h c F ω).code e).mark t := by
  have hF : ∀ᵐ ω ∂P, ∀ e v, diskSet γ A a4 ((F e ω).disk v) ∨ (F e ω).disk v = default := by
    refine ae_all_iff.2 fun e => ?_
    exact HasLawOn.ae (forest_law hγ H e) (forest_ae hγ e.opp a1 a4 a5 b2)
  have key : ∀ d : RDisk γ, diskSet γ A a4 d ∨ d = default → RDisk.mk γ (N d) = d := by
    rintro d (hd | rfl)
    · induction d using Quot.ind with
      | mk g => exact n1 g hd
    · exact n2
  filter_upwards [hF, chord_in hγ H.setting a1 b1 b2 a4 a5] with ω k1 k2 e t
  refine key _ ?_
  rcases lt_or_ge t 0 with ht | ht
  · rw [mark_neg ω e ht]; exact k1 e _
  · lift t to ℝ≥0 using ht
    rw [mark_pos]
    unfold markAt
    split_ifs with hq
    · exact k2 e _ _ hq.choose_spec.1
    · exact Or.inr rfl

/-! ## Off the jumps -/

/-- The jump at a positive time of a function on `ℝ` which on `[0,∞)` is `y`. -/
theorem jump_coe {y : ℝ≥0 → ℝ} (hy : IsCadlag y) {g : ℝ → ℝ} (hg : ∀ v : ℝ≥0, g v = y v) {u : ℝ≥0} (hu : 0 < u) :
    Lev.jump g u = Lev.jump y u := by
  obtain ⟨l, hl⟩ := hy.2 u
  have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  have h1 : Tendsto Real.toNNReal (𝓝[<] (u : ℝ)) (𝓝[<] u) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_real_toNNReal.tendsto (u : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (u : ℝ)))
      rwa [Real.toNNReal_coe] at this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h3 := (Real.toNNReal_lt_toNNReal_iff (NNReal.coe_pos.2 hu)).2 ht
      rwa [Real.toNNReal_coe] at h3
  have h2 : Tendsto g (𝓝[<] (u : ℝ)) (𝓝 l) := by
    refine (hl.comp h1).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < u from hu)] with t ht
    show y t.toNNReal = g t
    rw [← hg, Real.coe_toNNReal _ ht.1.le]
  unfold Lev.jump
  rw [leftLim_eq_of_tendsto h2, leftLim_eq_of_tendsto hl, hg]

theorem jump_zero (y : ℝ≥0 → ℝ) : Lev.jump y 0 = 0 := by
  unfold Lev.jump
  rw [leftLim_eq_of_eq_bot _ (by simp)]; simp

/-- **A mark off the downward jumps is the junk value.** -/
theorem mark_off (hγ : Range γ) (H : Full γ P h c F) :
    ∀ᵐ ω ∂P, ∀ e t, t ∉ falls ((figOf h c F ω).code e).path → ((figOf h c F ω).code e).mark t = default := by
  have S := H.setting
  obtain ⟨h1, h2, -⟩ := MoT.Sk33.n33_2 hγ S
  have h3 : ∀ᵐ ω ∂P, ∀ e, IsCadlag (netPath γ (h ω, c ω) e) := by
    refine ae_all_iff.2 fun e => ?_
    filter_upwards [(h1 e).cadlag] with ω hω
    have e1 : netPath γ (h ω, c ω) e = fun u => -Lev.path (fun u ω => -netPath γ (h ω, c ω) e u) ω u := by
      funext u; simp [Lev.path]
    rw [e1]
    exact ⟨fun t => (hω.1 t).neg, fun t => by obtain ⟨l, hl⟩ := hω.2 t; exact ⟨-l, hl.neg⟩⟩
  filter_upwards [h2, h3, ae_cadlag hγ H] with ω k2 k3 k4 e t ht
  rcases lt_or_ge t 0 with h0 | h0
  · rw [mark_neg ω e h0]
    refine (F e ω).off _ fun hv => ht ?_
    set v := (-t).toNNReal with hvd
    have hvr : -(v : ℝ) = t := by rw [hvd, Real.coe_toNNReal _ (by linarith)]; ring
    have h5 : Function.leftLim ((figOf h c F ω).code e).path t = (F e ω).path v := by
      rw [← hvr]; exact leftLim_leftLim (k4 e) v fun s hs => path_neg ω e hs
    show ((figOf h c F ω).code e).path t - Function.leftLim ((figOf h c F ω).code e).path t < 0
    rw [h5, path_neg ω e h0]
    have : 0 < (F e ω).path v - Function.leftLim (F e ω).path v := hv
    linarith
  · lift t to ℝ≥0 using h0
    rw [mark_pos]
    unfold markAt
    split_ifs with hq
    · exfalso
      obtain ⟨⟨U, b⟩, hb, hu⟩ := hq
      have hU : ∃ b, IsBubble (capOf (h ω, c ω).2) e U b := ⟨b, hb⟩
      have hm : MeasurableSet (({t} : Set ℝ≥0) ×ˢ (univ : Set (ℝ × RDisk γ))) := (measurableSet_singleton t).prod MeasurableSet.univ
      have m1 : cutList γ (h ω, c ω) e (({t} : Set ℝ≥0) ×ˢ univ) ≠ 0 := by
        unfold cutList
        rw [Measure.sum_apply _ hm]
        intro h0
        have := ENNReal.tsum_eq_zero.1 h0 ⟨U, hU⟩
        rw [Measure.dirac_apply' _ hm, indicator_of_mem] at this
        · exact one_ne_zero this
        · exact ⟨hu, mem_univ _⟩
      rw [k2 e] at m1
      unfold Lev.markMeasure at m1
      rw [Measure.sum_apply _ hm] at m1
      obtain ⟨r, hr⟩ := not_forall.1 fun h0 => m1 (ENNReal.tsum_eq_zero.2 h0)
      have hr' : (r : ℝ≥0) = t := by
        by_contra hne
        exact hr (by rw [Measure.dirac_apply' _ hm]; exact indicator_of_notMem (fun h => hne h.1) _)
      have hj : Lev.jump (netPath γ (h ω, c ω) e) t < 0 := by rw [← hr']; exact r.2
      have ht0 : 0 < t := pos_iff_ne_zero.2 fun h0 => by rw [h0, jump_zero] at hj; exact lt_irrefl _ hj
      refine ht ?_
      show Lev.jump ((figOf h c F ω).code e).path (t : ℝ) < 0
      rw [jump_coe (k3 e) (fun v => path_pos ω e v) ht0]
      exact hj
    · rfl

end MoT.S35Z2B
