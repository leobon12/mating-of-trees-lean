import IGBlueprint.S28Graph
import IGBlueprint.S28GraphData
import IGBlueprint.Meetings
import IGBlueprint.Lib.N34_4EveryMeeting

/-!
# The local rule at every meeting of the flow lines which carry the two walks

The rule holds at the fresh contacts of canonical lines, with the clause that no initial piece of one
is a reversed final piece of the other. Every time of a line is followed by a fresh time of a line
from a nearby seed at the same angle, so both clauses pass to every contact of the two lines.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint

namespace MoT

/-- The angle of the flow line carrying a walk of the given colour. -/
def colourAngle (i : Side) : ℝ := i.select (π / 2) (-π / 2)

/-- The walk of colour `i` from `z`, as a passage, with winding index zero at its start. -/
def walkPass (k : ℝ) (z : ℂ) (i : Side) (X : Ray) : Passage :=
  Passage.fromRay ⊤ z X (Seed.flow k 0 0) (colourAngle i) 0

/-- The walks of both colours from the marks `z`, all made from one whole-plane field. -/
def WalkFamily {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : ℕ → ℂ)
    (h : Ω → PlaneField) (X : Ω → ℕ × Side → Ray) : Prop :=
  SameField (.plane (Seed.flow k 0 0).r) k P (fun q => z q.1) (fun q => colourAngle q.2) h X

end MoT

namespace MoT.Pf.S18_N1

open IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N34_4
open IGBlueprint.Lib.N28_4 (Tame)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- No piece of `a` after `s` is a piece of `b` before `t` run backwards. -/
def NoReverse (a b : Passage) (s t : ℝ) : Prop :=
  ¬ ∃ u ∈ a.I, ∃ v ∈ b.I, s < u ∧ v < t ∧ a.piece s u = b.piece t v

/-- The rule and the absence of reversed pieces at the fresh contacts of the canonical passages
from two seeds. -/
private theorem ae_fresh_pair (h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5) (hk : flowing k)
    (hF : PlaneVersion (sd k) F) (θ φ : ℝ) {u v : ℂ} {S T : PlaneField → Ray}
    (hS : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) u θ id S)
    (hS' : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, S h = ((ray F θ u h).addIndex j).sequence)
    (hT : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) v φ id T)
    (hT' : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, T h = ((ray F φ v h).addIndex j).sequence) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t, Fr (ln F θ u h) s → Fr (ln F φ v h) t →
      ln F θ u h s = ln F φ v h t →
      RuleClauses k (Passage.fromRay ⊤ u (S h) (sd k) θ 0)
          (Passage.fromRay ⊤ v (T h) (sd k) φ 0) s t ∧
        NoReverse (Passage.fromRay ⊤ u (S h) (sd k) θ 0)
          (Passage.fromRay ⊤ v (T h) (sd k) φ 0) s t := by
  filter_upwards [IGBlueprint.Lib.N29_11Fin.ae_fresh_local2 h27 hk hF θ φ hS hS' hT hT', hS', hT',
    ae_ray hk hF θ u, ae_ray hk hF φ v] with h h1 ⟨i, hi⟩ ⟨j, hj⟩ hx hy s t hs ht hst
  have hpa : (Passage.fromRay ⊤ u (S h) (sd k) θ 0).pos = ln F θ u h := by
    rw [hi]; exact funext fun r => hx.pos_eq r
  have hpb : (Passage.fromRay ⊤ v (T h) (sd k) φ 0).pos = ln F φ v h := by
    rw [hj]; exact funext fun r => hy.pos_eq r
  have hfr : (Passage.fromRay ⊤ u (S h) (sd k) θ 0).freshAt
      (Passage.fromRay ⊤ v (T h) (sd k) φ 0) s t := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hi]; exact hx.fresh_iff.2 hs
    · rw [hj]; exact hy.fresh_iff.2 ht
    · rw [hpa, hpb]; exact hst
  obtain ⟨O, H, hrule⟩ := h1 s t hfr
  exact ⟨⟨hrule.1, fun hn => (hrule.2.1 hn).2⟩, hrule.2.2.2⟩

private theorem index_zero_offset (z : ℂ) (X : Ray) (k θ : ℝ) :
    (Passage.fromRay ⊤ z X (sd k) θ 0).offset = -θ * chi k := by
  change -θ * chi k - ((0 : ℤ) : ℝ) * (sd k).r = _
  push_cast; ring

/-- The seeds of the helping family: the point itself and a dense sequence about it. -/
private def seedAt (z : ℂ) : Option ℕ → ℂ := fun i =>
  i.elim z fun n => TopologicalSpace.denseSeq ℂ n + z

/-- The canonical passage from a point with its helping family. -/
private theorem ae_family (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2) (hk : flowing k)
    (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) :
    ∃ S : Option ℕ → PlaneField → Ray,
      (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (seedAt z i) θ id (S i)) ∧
      (∀ i, ∀ᵐ h ∂plaw (sd k),
        ∃ j : ℤ, S i h = ((ray F θ (seedAt z i) h).addIndex j).sequence) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (γ : Ω → Ray),
        HasLawOn P h (plaw (sd k)) → RaySample (.plane (sd k).r) (sd k) P z θ h γ →
        ∀ᵐ x ∂P, γ x = S none (h x)) ∧
      ∀ᵐ h ∂plaw (sd k),
        (∀ i, (Passage.fromRay ⊤ (seedAt z i) (S i h) (sd k) θ 0).pos = ln F θ (seedAt z i) h) ∧
        Helped k none (fun i => Passage.fromRay ⊤ (seedAt z i) (S i h) (sd k) θ 0)
          (fun i s => Fr (ln F θ (seedAt z i) h) s) := by
  have hprob := isProb_plaw (good hk)
  have hid : HasLawOn (plaw (sd k)) (fun H : PlaneField => H) (Background.plane (sd k).r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hid' : HasLawOn (plaw (sd k)) (fun H : PlaneField => H) (plaw (sd k)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  choose S _ hS hA using fun i => exists_sample (good hk) hF (seedAt z i) θ
  have hS' : ∀ i, ∀ᵐ h ∂plaw (sd k),
      ∃ j : ℤ, S i h = ((ray F θ (seedAt z i) h).addIndex j).sequence := fun i =>
    sample_ray hk hF (h := fun H => H) hid' (hS i)
  refine ⟨S, hS, hS', fun Ω _ P h γ hh hγ => sample_eq hF (hA none) hh hγ, ?_⟩
  have tame : ∀ᵐ h ∂plaw (sd k), ∀ i,
      Tame (Passage.fromRay ⊤ (seedAt z i) (S i h) (sd k) θ 0) := ae_all_iff.2 fun i =>
    N29_11.ae_tame (b := Background.plane (sd k).r) (P := plaw (sd k)) (h := fun H => H) hk
      (fits_plane hk) rfl hprob hid (hS i)
  have nice : ∀ᵐ h ∂plaw (sd k), ∀ i, Nice (ray F θ (seedAt z i) h) :=
    ae_all_iff.2 fun i => ae_ray hk hF θ (seedAt z i)
  have eq : ∀ᵐ h ∂plaw (sd k), ∀ i,
      ∃ j : ℤ, S i h = ((ray F θ (seedAt z i) h).addIndex j).sequence := ae_all_iff.2 hS'
  have rules := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    ae_fresh_pair h27 hk hF θ θ (hS i) (hS' i) (hS j) (hS' j)
  have germ : ∀ᵐ h ∂plaw (sd k), ∀ s, ∃ i u, Fr (ln F θ (seedAt z i) h) u ∧
      Germ (ln F θ z h) (ln F θ (seedAt z i) h) s u := by
    rcases le_or_gt k (8/3) with hk' | hk'
    · filter_upwards [ae_injective hk hk' hF θ z, ae_ray hk hF θ z] with h h2 h4 s
      exact ⟨none, s, fr_of_ridge (h4.ridge z) (h4.ne_seed s) fun r hr he => hr.ne (h2 he),
        1, one_pos, id, rfl,
        ⟨continuousOn_id, strictMonoOn_id, fun r _ => rfl⟩⟩
    · have hc : (sd k).ρ < avoid (sd k).q := by
        rw [rho_flow]
        show 2 - k < k / 2 - 2
        linarith
      have hG := (graph28_3 h27 h28 hk).1
      have hrep := (h28 (sd k) (good hk) hk.2 hc).1
      filter_upwards [ae_twin hk hG hF hrep θ (TopologicalSpace.denseRange_denseSeq ℂ) z]
        with h h2 s
      obtain ⟨i, u, hu, gu⟩ := h2 s
      exact ⟨some i, u, hu, gu⟩
  filter_upwards [tame, nice, eq, rules, germ] with h ta ni eq ru ge
  have hpos : ∀ i, (Passage.fromRay ⊤ (seedAt z i) (S i h) (sd k) θ 0).pos =
      ln F θ (seedAt z i) h := fun i => by
    obtain ⟨j, hj⟩ := eq i
    rw [hj]; exact funext fun r => (ni i).pos_eq r
  refine ⟨hpos, ?_⟩
  constructor
  · exact ta
  · intro i j
    rw [show (Passage.fromRay ⊤ (seedAt z i) (S i h) (sd k) θ 0).offset = -θ * chi k from
        index_zero_offset _ _ _ _,
      show (Passage.fromRay ⊤ (seedAt z j) (S j h) (sd k) θ 0).offset = -θ * chi k from
        index_zero_offset _ _ _ _]
  · intro i s hs
    have R := (ni i).ridge (seedAt z i)
    obtain ⟨d, hd, -, hi⟩ := R.arc s
    exact fresh_open R.cont ⟨d, hd, hi⟩ hs
  · have R := (ni none).ridge (seedAt z none)
    exact fresh_exists R.cont R.bot ((ni none).ne_seed 0)
  · intro i j s t hs ht hst hsame
    rw [hpos i, hpos j] at hst
    exact ((ru i j s t hs ht hst).1.1 hsame).1
  · intro s
    obtain ⟨i, u, hu, e, he, σ, rfl, fσ⟩ := ge s
    refine ⟨i, σ s, hu, e, he, σ, rfl, fσ.cont, fσ.mono, fun r hr => ?_⟩
    rw [hpos i, hpos none]
    exact fσ.pos r hr

/-- The absence of reversed pieces passes from the good times of two helped passages to every
contact of the two base passages. -/
private theorem noReverse_all {ι κ : Type} (hk : chi k ≠ 0) {i0 : ι} {j0 : κ} {a : ι → Passage}
    {b : κ → Passage} {F : ι → ℝ → Prop} {G : κ → ℝ → Prop} (ha : Helped k i0 a F)
    (hb : Helped k j0 b G)
    (hab : ∀ i j s t, F i s → G j t → (a i).pos s = (b j).pos t → NoReverse (a i) (b j) s t)
    (s t : ℝ) (hst : (a i0).pos s = (b j0).pos t) : NoReverse (a i0) (b j0) s t := by
  rintro ⟨u, -, v, -, hsu, hvt, hp⟩
  obtain ⟨i, σ1, hF, hA⟩ := untwisted hk i0 a ha.tame ha.offset F ha.isOpen ha.nonempty ha.rule
    ha.germ s
  obtain ⟨j, τ1, hG, hB⟩ := untwisted hk j0 b hb.tame hb.offset G hb.isOpen hb.nonempty hb.rule
    hb.germ t
  have la : ∀ q ∈ Icc s u, LocArc (a i0).pos q := fun q _ => locArc_of ((ha.tame i0).arcs q)
  have lb : ∀ q ∈ Icc (-t) (-v), LocArc (neg (b j0).pos) q := fun q _ => by
    simpa using (locArc_of ((hb.tame j0).arcs (-q))).neg
  have hrev : arc (b j0).pos t v = arc (neg (b j0).pos) (-t) (-v) := by
    unfold arc neg; congr 1; funext r; congr 2; ring_nf
  obtain ⟨σ, σs, -, hσ⟩ := fol_of_piece hsu (neg_lt_neg hvt) la lb (hp.trans hrev)
  have h1 : ∀ᶠ x in 𝓝[Icc s u] s, (a i0).pos x = (a i).pos (σ1 x) :=
    nhdsWithin_le_nhds hA.pos
  have hρ : Tendsto (fun x => -σ x) (𝓝[Icc s u] s) (𝓝 t) := by
    have h0 : Tendsto σ (𝓝[Icc s u] s) (𝓝 (σ s)) := hσ.cont s (left_mem_Icc.2 hsu.le)
    have := h0.neg
    rwa [σs, neg_neg] at this
  have h2 : ∀ᶠ x in 𝓝[Icc s u] s, (b j0).pos (-σ x) = (b j).pos (τ1 (-σ x)) :=
    hρ.eventually hB.pos
  obtain ⟨e, he, hP⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
  set r1 := min u (s + e / 2) with hr1
  have hsr : s < r1 := lt_min hsu (by linarith)
  have hsub : Icc s r1 ⊆ Icc s u := Icc_subset_Icc_right (min_le_left _ _)
  have hP' : ∀ x ∈ Icc s r1, (a i0).pos x = (a i).pos (σ1 x) ∧
      (b j0).pos (-σ x) = (b j).pos (τ1 (-σ x)) := fun x hx => by
    refine hP ⟨?_, hsub hx⟩
    have := hx.2.trans (min_le_right u (s + e / 2))
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
    linarith
  have hback : MapsTo σ1.symm (Icc (σ1 s) (σ1 r1)) (Icc s r1) := fun x hx =>
    ⟨by simpa using σ1.symm.monotone hx.1, by simpa using σ1.symm.monotone hx.2⟩
  set φ : ℝ → ℝ := fun x => -τ1 (-σ (σ1.symm x)) with hφ
  have fol : Fol (a i).pos (neg (b j).pos) (σ1 s) (σ1 r1) φ := by
    refine ⟨?_, ?_, ?_⟩
    · have c1 : ContinuousOn (fun x => σ (σ1.symm x)) (Icc (σ1 s) (σ1 r1)) :=
        (hσ.cont.mono hsub).comp σ1.symm.toHomeomorph.continuous.continuousOn hback
      exact (τ1.toHomeomorph.continuous.comp_continuousOn c1.neg).neg
    · intro x hx y hy hxy
      have h := hσ.mono (hsub (hback hx)) (hsub (hback hy)) (σ1.symm.strictMono hxy)
      exact neg_lt_neg (τ1.strictMono (neg_lt_neg h))
    · intro x hx
      have m := hback hx
      have q := hP' _ m
      change (b j).pos (- -τ1 (-σ (σ1.symm x))) = (a i).pos x
      rw [neg_neg, ← q.2]
      exact (hσ.pos _ (hsub m)).trans (q.1.trans (by rw [σ1.apply_symm_apply]))
  have hφs : φ (σ1 s) = -τ1 t := by
    simp only [hφ, σ1.symm_apply_apply, σs, neg_neg]
  have hφr : φ (σ1 r1) = -τ1 (-σ r1) := by
    simp only [hφ, σ1.symm_apply_apply]
  have hlt : -σ r1 < t := by
    have := hσ.mono (left_mem_Icc.2 hsu.le) (hsub (right_mem_Icc.2 hsr.le)) hsr
    rw [σs] at this
    linarith
  have ca : ContinuousOn (a i).pos (Icc (σ1 s) (σ1 r1)) := (ha.tame i).cont.continuousOn
  have cb : ContinuousOn (neg (b j).pos) (Icc (φ (σ1 s)) (φ (σ1 r1))) :=
    ((hb.tame j).cont.comp continuous_neg).continuousOn
  have eq := arc_of_fol (σ1.strictMono hsr) ca cb fol
  rw [hφs, hφr] at eq
  have hrev' : arc (neg (b j).pos) (-τ1 t) (-τ1 (-σ r1)) = arc (b j).pos (τ1 t) (τ1 (-σ r1)) := by
    unfold arc neg; congr 1; funext r; congr 2; ring_nf
  have hpos : (a i).pos (σ1 s) = (b j).pos (τ1 t) := by
    rw [← hA.pos.self_of_nhds, ← hB.pos.self_of_nhds]
    exact hst
  refine hab i j _ _ hF hG hpos ⟨σ1 r1, ?_, τ1 (-σ r1), ?_, σ1.strictMono hsr,
    τ1.strictMono hlt, eq.trans hrev'⟩
  · rw [(ha.tame i).all]; exact mem_univ _
  · rw [(hb.tame j).all]; exact mem_univ _

private theorem countable_side : Countable Side :=
  Function.Injective.countable (f := fun s : Side => decide (s = Side.left))
    (by intro a b; cases a <;> cases b <;> simp)

/-- The facts of one outcome: all the walks are tame, have the winding offset of their colour, and
obey the rule at every contact. -/
structure Good (k : ℝ) (a : ℕ × Side → Passage) : Prop where
  arcs : ∀ q s, (a q).localArc s
  tame : ∀ q, Tame (a q)
  offset : ∀ q, (a q).offset = -colourAngle q.2 * chi k
  meet : ∀ q q' s t, (a q).pos s = (a q').pos t →
    RuleClauses k (a q) (a q') s t ∧ NoReverse (a q) (a q') s t

private theorem ae_good {Ω : Type} [MeasurableSpace Ω] (hk : flowing k) (P : Measure Ω)
    (z : ℕ → ℂ) (h : Ω → PlaneField) (X : Ω → ℕ × Side → Ray) (hX : WalkFamily k P z h X) :
    ∀ᵐ x ∂P, Good k (fun q => walkPass k (z q.1) q.2 (X x q)) := by
  have := countable_side
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := @IGBlueprint.n27_5
  have h28 : Frozen28_2 := @IGBlueprint.n28_2
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hk
  have hh : HasLawOn P h (plaw (sd k)) := hX.2.2.2.1
  have hh' : P.map h = plaw (sd k) := hh.2
  choose S hS hS' eS fS using fun q : ℕ × Side =>
    ae_family h27 h28 hk hF (colourAngle q.2) (z q.1)
  have fresh := ae_all_iff.2 fun q : ℕ × Side => ae_all_iff.2 fun q' : ℕ × Side =>
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      ae_fresh_pair h27 hk hF (colourAngle q.2) (colourAngle q'.2) (hS q i) (hS' q i) (hS q' j)
        (hS' q' j)
  have fam := ae_all_iff.2 fS
  rw [← hh'] at fresh fam
  replace fresh := ae_of_ae_map hh.1 fresh
  replace fam := ae_of_ae_map hh.1 fam
  have eX : ∀ᵐ x ∂P, ∀ q, X x q = S q none (h x) := ae_all_iff.2 fun q =>
    eS q Ω P h (fun x => X x q) hh (hX.2.2.2.2 q)
  have hk0 : chi k ≠ 0 := (chi_pos_of_lt hk.1 hk.2).ne'
  filter_upwards [fresh, fam, eX] with x fr fm e
  have e' : (fun q => walkPass k (z q.1) q.2 (X x q)) = fun q =>
      Passage.fromRay ⊤ (seedAt (z q.1) none) (S q none (h x)) (sd k) (colourAngle q.2) 0 := by
    funext q; rw [e q]; rfl
  rw [e']
  refine ⟨fun q s => ((fm q).2.tame none).arcs s, fun q => (fm q).2.tame none,
    fun q => index_zero_offset _ _ _ _, fun q q' s t hst => ?_⟩
  have hab : ∀ i j s t, Fr (ln F (colourAngle q.2) (seedAt (z q.1) i) (h x)) s →
      Fr (ln F (colourAngle q'.2) (seedAt (z q'.1) j) (h x)) t →
      (Passage.fromRay ⊤ (seedAt (z q.1) i) (S q i (h x)) (sd k) (colourAngle q.2) 0).pos s =
        (Passage.fromRay ⊤ (seedAt (z q'.1) j) (S q' j (h x)) (sd k) (colourAngle q'.2) 0).pos t →
      RuleClauses k
          (Passage.fromRay ⊤ (seedAt (z q.1) i) (S q i (h x)) (sd k) (colourAngle q.2) 0)
          (Passage.fromRay ⊤ (seedAt (z q'.1) j) (S q' j (h x)) (sd k) (colourAngle q'.2) 0) s t ∧
        NoReverse
          (Passage.fromRay ⊤ (seedAt (z q.1) i) (S q i (h x)) (sd k) (colourAngle q.2) 0)
          (Passage.fromRay ⊤ (seedAt (z q'.1) j) (S q' j (h x)) (sd k) (colourAngle q'.2) 0) s t := by
    intro i j s t hs ht hst
    rw [(fm q).1 i, (fm q').1 j] at hst
    exact fr q q' i j s t hs ht hst
  exact ⟨all_contacts hk0 (fm q).2 (fm q').2
      (fun i j s t hs ht hst => (hab i j s t hs ht hst).1) s t hst,
    noReverse_all hk0 (fm q).2 (fm q').2
      (fun i j s t hs ht hst => (hab i j s t hs ht hst).2) s t hst⟩

private theorem flowing_of {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : flowing (γ ^ 2) :=
  ⟨pow_pos hγ.1 2, by nlinarith [hγ.1, hγ.2]⟩

theorem n18_1_sample (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℕ → ℂ) :
    ∃ X : PlaneField → ℕ × Side → Ray,
      WalkFamily (γ ^ 2) (Background.plane (Seed.flow (γ ^ 2) 0 0).r).law z id X := by
  have hk : flowing (γ ^ 2) := flowing_of hγ
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := @IGBlueprint.n27_5
  have h28 : Frozen28_2 := @IGBlueprint.n28_2
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hk
  choose S _ hS _ using fun q : ℕ × Side => exists_sample (good hk) hF (z q.1) (colourAngle q.2)
  exact ⟨fun H q => S q H, hk, fits_plane hk, isProb_plaw (good hk),
    ⟨aemeasurable_id, Measure.map_id⟩, hS⟩

/-- A signed gap is the offset of the second walk minus that of the first, up to whole periods. -/
private theorem gap_eq {κ : ℝ} {a : ℕ × Side → Passage} (g : Good κ a) {q q' : ℕ × Side}
    {s t d : ℝ} {e : Side} (h : (a q).signed (a q') κ s t e d) :
    ∃ n : ℤ, d = (colourAngle q.2 - colourAngle q'.2) * chi κ + (n : ℝ) * (2 * π * chi κ) := by
  obtain ⟨-, f, -, -, m, n, -, hd⟩ := h
  refine ⟨n - m, ?_⟩
  rw [hd, g.offset q, g.offset q']
  unfold period
  ring

private theorem colour_diff {i j : Side} :
    i = j ∧ colourAngle i - colourAngle j = 0 ∨
      i ≠ j ∧ (colourAngle i - colourAngle j = π ∨ colourAngle i - colourAngle j = -π) := by
  cases i <;> cases j
  · exact Or.inl ⟨rfl, sub_self _⟩
  · exact Or.inr ⟨by decide, Or.inl (by show π / 2 - (-π / 2) = π; ring)⟩
  · exact Or.inr ⟨by decide, Or.inr (by show -π / 2 - π / 2 = -π; ring)⟩
  · exact Or.inl ⟨rfl, sub_self _⟩

theorem n18_1 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (z : ℕ → ℂ) (h : Ω → PlaneField) (X : Ω → ℕ × Side → Ray)
    (hX : WalkFamily (γ ^ 2) P z h X) :
    ∀ᵐ x ∂P,
      let a := fun q : ℕ × Side => walkPass (γ ^ 2) (z q.1) q.2 (X x q)
      (∀ q s, (a q).localArc s) ∧
      ∀ (q q' : ℕ × Side) (s t : ℝ), (a q).pos s = (a q').pos t →
        (a q).matchedOut (a q') (γ ^ 2) s t ∨
          ((a q).rule (a q') (γ ^ 2) s t ∧
            (∀ e d, (a q).signed (a q') (γ ^ 2) s t e d →
              ∃ n : ℤ, d = n * (period (γ ^ 2) / 2)) ∧
            ¬ ∃ u ∈ (a q).I, ∃ v ∈ (a q').I, s < u ∧ v < t ∧
              (a q).piece s u = (a q').piece t v) := by
  filter_upwards [ae_good (flowing_of hγ) P z h X hX] with x g
  intro a
  change Good (γ ^ 2) a at g
  refine ⟨g.arcs, fun q q' s t hst => ?_⟩
  by_cases hm : (a q).matchedOut (a q') (γ ^ 2) s t
  · exact Or.inl hm
  obtain ⟨hr, hn⟩ := g.meet q q' s t hst
  refine Or.inr ⟨hr.2 fun hs => hm (hr.1 hs).2, fun e d hd => ?_, hn⟩
  obtain ⟨n, hn'⟩ := gap_eq g hd
  unfold period
  rcases colour_diff (i := q.2) (j := q'.2) with ⟨-, h0⟩ | ⟨-, h1 | h1⟩
  · exact ⟨2 * n, by rw [hn', h0]; push_cast; ring⟩
  · exact ⟨2 * n + 1, by rw [hn', h1]; push_cast; ring⟩
  · exact ⟨2 * n - 1, by rw [hn', h1]; push_cast; ring⟩

/-- The two window inequalities. -/
private theorem window {κ : ℝ} (hκ : 0 < κ) :
    0 < chi κ → (κ ≤ 8 / 3 → 2 * lam κ - π * chi κ ≤ 2 * π * chi κ) ∧
      (κ ≤ 2 → 2 * lam κ - π * chi κ ≤ π * chi κ) := by
  intro _
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hs2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have hl : lam κ = π / Real.sqrt κ := rfl
  have hc : chi κ = 2 / Real.sqrt κ - Real.sqrt κ / 2 := rfl
  have key : ∀ m : ℝ, m * π * chi κ - (2 * lam κ - π * chi κ) =
      π * (2 * (m + 1) - 2 - (m + 1) * Real.sqrt κ ^ 2 / 2) / Real.sqrt κ := by
    intro m
    rw [hl, hc]; field_simp; ring
  constructor
  · intro h
    have := key 2
    rw [hs2] at this
    have : 0 ≤ 2 * π * chi κ - (2 * lam κ - π * chi κ) := by
      rw [this]
      exact div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hs.le
    linarith
  · intro h
    have := key 1
    rw [hs2, one_mul] at this
    have : 0 ≤ π * chi κ - (2 * lam κ - π * chi κ) := by
      rw [this]
      exact div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hs.le
    linarith

theorem n18_1_contact {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 8 / 3)
    (P : Measure Ω) (z : ℕ → ℂ) (h : Ω → PlaneField) (X : Ω → ℕ × Side → Ray)
    (hX : WalkFamily (γ ^ 2) P z h X) :
    ∀ᵐ x ∂P,
      let a := fun q : ℕ × Side => walkPass (γ ^ 2) (z q.1) q.2 (X x q)
      ∀ (q q' : ℕ × Side) (s t : ℝ), q.2 = q'.2 → (a q).pos s = (a q').pos t →
        (a q).matchedOut (a q') (γ ^ 2) s t := by
  have fl := flowing_of hγ
  have c0 : 0 < chi (γ ^ 2) := chi_pos_of_lt fl.1 fl.2
  filter_upwards [ae_good fl P z h X hX] with x g
  intro a q q' s t hc hst
  change Good (γ ^ 2) a at g
  obtain ⟨hr, -⟩ := g.meet q q' s t hst
  by_cases hs : (a q).sameIn (a q') s t
  · exact (hr.1 hs).2
  obtain ⟨⟨e, d, hd⟩, hall, -⟩ := hr.2 hs
  obtain ⟨⟨lo, hi⟩, -, -, hz, -⟩ := hall e d hd
  refine hz.1 ?_
  obtain ⟨n, hn⟩ := gap_eq g hd
  rw [hc, sub_self, zero_mul, zero_add] at hn
  have w := (window fl.1 c0).1 hk
  have p0 : 0 < π * chi (γ ^ 2) := mul_pos Real.pi_pos c0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, e.sign * d = (m : ℝ) * (2 * π * chi (γ ^ 2)) := by
    cases e
    · exact ⟨-n, by rw [hn]; simp only [Side.sign]; push_cast; ring⟩
    · exact ⟨n, by rw [hn]; simp only [Side.sign]; ring⟩
  rw [hm] at lo hi ⊢
  have m1 : (m : ℝ) < 1 := by
    by_contra c
    push Not at c
    nlinarith
  have m2 : (-1 : ℝ) < m := by
    by_contra c
    push Not at c
    nlinarith
  have : m = 0 := by
    have a1 : m < 1 := by exact_mod_cast m1
    have a2 : -1 < m := by exact_mod_cast m2
    omega
  rw [this]; simp

/-- Two arguments of one vector cannot differ by half a turn. -/
private theorem not_half_turn {x y : ℝ} {w : ℂ} (hx : ArgOf x w) (hy : ArgOf y w)
    (h : x - y = π ∨ x - y = -π) : False := by
  have hw : (‖w‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.2 hx.1)
  have e : cis x = cis y := mul_left_cancel₀ hw (hx.2.symm.trans hy.2)
  have e2 : cis x = -cis y := by
    unfold cis
    rcases h with h | h
    · rw [show x = y + π by linarith]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    · rw [show x = y - π by linarith]
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have : cis y = 0 := by
    have := e.symm.trans e2
    linear_combination this / 2
  exact Complex.exp_ne_zero _ this

/-- Walks of different colours never run on together. -/
private theorem not_matchedOut {κ : ℝ} (c0 : chi κ ≠ 0) {a : ℕ × Side → Passage} (g : Good κ a)
    {q q' : ℕ × Side} (hq : q.2 ≠ q'.2) {s t : ℝ} (hst : (a q).pos s = (a q').pos t) :
    ¬ (a q).matchedOut (a q') κ s t := by
  rintro ⟨u, -, v, -, hsu, htv, hp, hag⟩
  have la : ∀ r ∈ Icc s u, LocArc (a q).pos r := fun r _ => locArc_of (g.arcs q r)
  have lb : ∀ r ∈ Icc t v, LocArc (a q').pos r := fun r _ => locArc_of (g.arcs q' r)
  obtain ⟨σ, σs, σu, hσ⟩ := fol_of_piece hsu htv la lb hp
  obtain ⟨d, hd, -, -, hi, hl⟩ := g.arcs q s
  obtain ⟨d', hd', -, -, -, hl'⟩ := g.arcs q' t
  have hσt : Tendsto σ (𝓝[>] s) (𝓝 t) := by
    have := (hσ.cont s (left_mem_Icc.2 hsu.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hsu)
    simpa only [ContinuousWithinAt, σs] using this
  have hpair : Tendsto (fun r => (((s, t), (r, σ r)) : (ℝ × ℝ) × (ℝ × ℝ))) (𝓝[>] s)
      (𝓝 ((s, t), (s, t))) :=
    tendsto_const_nhds.prodMk_nhds ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds hσt)
  have e1 : ∀ᶠ r in 𝓝[>] s, r ∈ Ioo s (min u (s + d)) :=
    Ioo_mem_nhdsGT (lt_min hsu (by linarith))
  have e2 : ∀ᶠ r in 𝓝[>] s, σ r < t + d' := hσt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨r, ⟨r1, r2⟩, hr⟩ :=
    ((e1.and e2).and (hpair.eventually (hag s (left_mem_Icc.2 hsu.le) t (left_mem_Icc.2 htv.le)
      hst))).exists
  have rs : r ∈ Icc s u := ⟨r1.1.le, (r1.2.trans_le (min_le_left _ _)).le⟩
  have tσ : t < σ r := by
    have := hσ.mono (left_mem_Icc.2 hsu.le) rs r1.1
    rwa [σs] at this
  have σv : σ r ≤ v := σu ▸ hσ.mono.monotoneOn rs (right_mem_Icc.2 hsu.le) rs.2
  have hpos : (a q).pos r = (a q').pos (σ r) := (hσ.pos r rs).symm
  have eq := hr (left_mem_Icc.2 hsu.le) (left_mem_Icc.2 htv.le) rs ⟨tσ.le, σv⟩ r1.1 tσ hst hpos
  change (a q).offset + chi κ * (a q).arg s r = (a q').offset + chi κ * (a q').arg t (σ r) at eq
  rw [g.offset q, g.offset q'] at eq
  have diff : (a q).arg s r - (a q').arg t (σ r) = colourAngle q.2 - colourAngle q'.2 := by
    have : chi κ * ((a q).arg s r - (a q').arg t (σ r) - (colourAngle q.2 - colourAngle q'.2))
        = 0 := by linear_combination eq
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left c0)
  have m1 : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have m2 : r ∈ Icc (s - d) (s + d) :=
    ⟨by linarith [r1.1], (r1.2.trans_le (min_le_right _ _)).le⟩
  have A := hl.2 (s, r) ⟨m1, m2, r1.1⟩
  have B := hl'.2 (t, σ r) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, r2.le⟩, tσ⟩
  dsimp only at A B
  rw [← hpos, ← hst] at B
  rcases colour_diff (i := q.2) (j := q'.2) with ⟨h0, -⟩ | ⟨-, h1⟩
  · exact hq h0
  · exact not_half_turn A B (by rw [diff]; exact h1)

theorem n18_1_low {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2)
    (P : Measure Ω) (z : ℕ → ℂ) (h : Ω → PlaneField) (X : Ω → ℕ × Side → Ray)
    (hX : WalkFamily (γ ^ 2) P z h X) :
    ∀ᵐ x ∂P,
      let a := fun q : ℕ × Side => walkPass (γ ^ 2) (z q.1) q.2 (X x q)
      ∀ (q q' : ℕ × Side) (s t : ℝ), q.2 ≠ q'.2 → (a q).pos s ≠ (a q').pos t := by
  have fl := flowing_of hγ
  have c0 : 0 < chi (γ ^ 2) := chi_pos_of_lt fl.1 fl.2
  filter_upwards [ae_good fl P z h X hX] with x g
  intro a q q' s t hc hst
  change Good (γ ^ 2) a at g
  have nm := not_matchedOut c0.ne' g hc hst
  obtain ⟨hr, -⟩ := g.meet q q' s t hst
  have hs : ¬ (a q).sameIn (a q') s t := fun hs => nm (hr.1 hs).2
  obtain ⟨⟨e, d, hd⟩, hall, -⟩ := hr.2 hs
  obtain ⟨⟨lo, hi⟩, -⟩ := hall e d hd
  obtain ⟨n, hn⟩ := gap_eq g hd
  have w := (window fl.1 c0).2 hk
  have p0 : 0 < π * chi (γ ^ 2) := mul_pos Real.pi_pos c0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, e.sign * d = (2 * (m : ℝ) + 1) * (π * chi (γ ^ 2)) := by
    rcases colour_diff (i := q.2) (j := q'.2) with ⟨h0, -⟩ | ⟨-, h1 | h1⟩
    · exact absurd h0 hc
    · cases e
      · exact ⟨-n - 1, by rw [hn, h1]; simp only [Side.sign]; push_cast; ring⟩
      · exact ⟨n, by rw [hn, h1]; simp only [Side.sign]; ring⟩
    · cases e
      · exact ⟨-n, by rw [hn, h1]; simp only [Side.sign]; push_cast; ring⟩
      · exact ⟨n - 1, by rw [hn, h1]; simp only [Side.sign]; push_cast; ring⟩
  rw [hm] at lo hi
  have m1 : (m : ℝ) < 0 := by
    by_contra c
    push Not at c
    nlinarith
  have m2 : (-1 : ℝ) < m := by
    by_contra c
    push Not at c
    nlinarith
  have a1 : m < 0 := by exact_mod_cast m1
  have a2 : -1 < m := by exact_mod_cast m2
  omega

theorem n18_1_merge {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (z : ℕ → ℂ) (h : Ω → PlaneField) (X : Ω → ℕ × Side → Ray)
    (hX : WalkFamily (γ ^ 2) P z h X) :
    ∀ᵐ x ∂P, ∀ (i : Side) (n m : ℕ), z n ≠ z m →
      coalesce (γ ^ 2) (colourAngle i) (z n) (z m) (X x (n, i)) (X x (m, i)) := by
  have := countable_side
  have key : ∀ i : Side, ∀ᵐ x ∂P, ∀ n m : ℕ, z n ≠ z m →
      coalesce (γ ^ 2) (colourAngle i) (z n) (z m) (X x (n, i)) (X x (m, i)) := fun i => by
    have hf : SameField (.plane (Seed.flow (γ ^ 2) 0 0).r) (γ ^ 2) P z (fun _ => colourAngle i)
        h (fun x n => X x (n, i)) :=
      ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, fun n => hX.2.2.2.2 (n, i)⟩
    exact ((IGBlueprint.n28_4 (γ ^ 2) (colourAngle i) (.plane (Seed.flow (γ ^ 2) 0 0).r) P z h
      (fun x n => X x (n, i)) hf).2 rfl).1
  exact ae_all_iff.2 key

end MoT.Pf.S18_N1
