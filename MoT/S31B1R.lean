import MoT.S31B1Q
import MoT.S31B1L
import MoT.S29N1M

/-!
# Piece 31.B1, part R: from the critical chain to the middle of the sample

`spot_unique`: two gluings of the same forests to the same chain have the same contour in every bead. `crit_restart`: for almost every critical
chain `m₀` and every good chain `m'` whose forests are the forests of `m₀` after `u`, the beads of `m'` lie in those of `m₀` (`Inside`).
`ae_inside`: so do the beads of the middle of `x'` in those of the middle of `x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.For MoT.Lev MoT.Sk28

variable {γ : ℝ} {m m₀ m' : RawChain (Dec hWin 1)} {F : (s : Side) → Forest γ s} {φ φ' : Side → Pos → Pos} {k : ℕ}

theorem mulChart_one : mulChart (((1 : ℝ≥0) : ℝ) : ℂ) = id := funext fun z => by simp [mulChart]

theorem dilation_one : dilation (1 : ℝ≥0) = id := by
  have h1 : mulChart 1 = id := funext fun z => one_mul z
  have h2 : atInfinity id = id := by rw [← h1]; exact mulSph_one
  show atInfinity (mulChart (((1 : ℝ≥0) : ℝ) : ℂ)) = id
  rw [mulChart_one, h2]

/-- Two gluings of the same forests to the same chain have the same contour in every bead. -/
theorem spot_unique (hγ : 0 < Lev.cStable (4 / γ ^ 2)) (hF : Fair F) (hL : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), OneVisit F (Lev.lineTime (F .left).path y))
    (W : Welding γ m F φ) (W' : Welding γ m F φ') (E : Ends m) (hk : (m k).isSome) : spot γ F φ k = spot γ F φ' k := by
  have run : ∀ {φ : Side → Pos → Pos}, Welding γ m F φ → ∀ {j n p}, m j = some (n, p) → ∃ θ, Run (spot γ F φ j) (p.2 0) θ := fun W j n p hj => by
    obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := W.chord j n p.1 p.2 hj
    exact ⟨θ, h1, h2, h3, h4, h5, h6, (E j n p hj).1, (E j n p hj).2⟩
  have runs : ∀ {φ : Side → Pos → Pos}, Welding γ m F φ → ∀ j, (m j).isSome → ∃ c θ, Run (spot γ F φ j) c θ := fun W j hj => by
    obtain ⟨⟨n, q⟩, hq⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨θ, h⟩ := run W hq
    exact ⟨_, θ, h⟩
  obtain ⟨⟨n, p⟩, hp⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨θ, r⟩ := run W hp
  obtain ⟨θ', r'⟩ := run W' hp
  have hc : p.2 0 = (p.2 0).map (dilation (1 : ℝ≥0)) := by rw [dilation_one]; exact (Lib.N1_1.map_id _).symm
  obtain ⟨R, L⟩ := exists_link one_pos r (hc ▸ r')
  have T : Twin γ m F φ k m F φ' k 1 p.1 p.1 (p.2 0) (p.2 0) θ θ' R :=
    ⟨one_pos, W, W', hF, hF, ⟨n, p.2, hp, rfl⟩, ⟨n, p.2, hp, rfl⟩, by rw [inv_one, mulChart_one, chg_id], hc, runs W, runs W', r, r', L⟩
  -- a point of the left bank inside the bead, visited once
  have hgood := fun s => (hF.good s).1
  obtain ⟨b1, b2⟩ := S31B4.welded_bank hgood W .left k
  have b3 := (S31B4.welded_bank hgood W' .left k).2
  set f : ℝ → Sph := fun y => bankVec γ (forget m) .left y k with hf
  obtain ⟨y, hy0, hy1, hy2, hy3⟩ : ∃ y, 0 < y ∧ f y ≠ pt 0 ∧ f y ≠ pole ∧ OneVisit F (Lev.lineTime (F .left).path y) := by
    have a0 : f 0 = pt 0 := S35S4A.ahead fun _ => by simp
    obtain ⟨Y, hY, a1⟩ : ∃ Y, 0 ≤ Y ∧ f Y = pole := by
      obtain ⟨v₁, hv₁⟩ := r.one
      obtain ⟨Y, h1, h2⟩ := (((S33P2.lineTime_top (hgood .left)).eventually_ge_atTop v₁).and (eventually_ge_atTop 0)).exists
      exact ⟨Y, h2, (b2 Y h2).symm.trans (r.high (hv₁.symm.le.trans (r.mono h1)))⟩
    -- the open set of these places is not empty
    have ho : ∃ y, 0 < y ∧ f y ≠ pt 0 ∧ f y ≠ pole := by
      by_contra! hc
      have h1 : IsPreconnected (f '' Icc 0 Y) := isPreconnected_Icc.image _ (b1.mono Icc_subset_Ici_self)
      have h2 : (f '' Icc 0 Y).Finite := (toFinite ({pt 0, pole} : Set Sph)).subset (by
        rintro _ ⟨y, hy, rfl⟩
        rcases hy.1.eq_or_lt with h | h
        · left; rw [← h]; exact a0
        · by_cases h3 : f y = pt 0
          · exact .inl h3
          · exact .inr (hc y h h3))
      refine h1.infinite_of_nontrivial ⟨_, ⟨0, ⟨le_rfl, hY⟩, rfl⟩, _, ⟨Y, ⟨hY, le_rfl⟩, rfl⟩, ?_⟩ h2
      rw [a0, a1]; exact OnePoint.coe_ne_infty _
    obtain ⟨y, h1, h2, h3⟩ := ho
    have h4 : ∀ᶠ z in 𝓝 y, 0 < z ∧ f z ≠ pt 0 ∧ f z ≠ pole := by
      have h5 : ContinuousAt f y := b1.continuousAt (Ici_mem_nhds h1)
      exact (lt_mem_nhds h1).and ((h5.eventually_ne h2).and (h5.eventually_ne h3))
    obtain ⟨V, hV, hVo, hyV⟩ := mem_nhds_iff.1 h4
    have h6 : ∃ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), z ∈ V := by
      rw [Filter.Frequently, ae_iff]
      have h7 : V ⊆ Ioi 0 := fun z hz => (hV hz).1
      have h8 : {z | ¬ ¬ z ∈ V} = V := by ext; simp
      rw [h8, Measure.restrict_apply hVo.measurableSet, inter_eq_left.2 h7]
      exact (hVo.measure_pos _ ⟨y, hyV⟩).ne'
    obtain ⟨z, hz, hz'⟩ := (h6.and_eventually hL).exists
    exact ⟨z, (hV hz).1, (hV hz).2.1, (hV hz).2.2, hz'⟩
  set v₀ := Lev.lineTime (F .left).path y
  have e1 : spot γ F φ k v₀ = f y := b2 y hy0.le
  have e2 : spot γ F φ' k v₀ = f y := b3 y hy0.le
  obtain ⟨v₁, hR⟩ := L.dom v₀ (r.mem (e1 ▸ hy1) (e1 ▸ hy2))
  have e3 := L.val _ _ hR
  rw [dilation_one, id, e1] at e3
  rw [show v₁ = v₀ from spot_once W' hy3 (e2 ▸ hy1) (e2 ▸ hy2) (e3.trans e2.symm)] at hR
  have same : ∀ v v', R v v' → v = v' := fun v v' h => by simpa using T.clock hγ hR h
  -- equal inside, hence everywhere
  funext v
  by_cases h1 : θ v ∈ Ioo (0 : ℝ) 1
  · obtain ⟨v', hv'⟩ := L.dom v h1
    obtain rfl := same v v' hv'
    rw [L.val _ _ hv', dilation_one, id]
  have h2 : θ' v ∉ Ioo (0 : ℝ) 1 := fun h => by
    obtain ⟨v', hv'⟩ := L.cod v h
    obtain rfl := same v' v hv'
    exact h1 (L.mem _ _ hv').1
  have m1 := L.mem _ _ hR
  rcases lt_trichotomy v v₀ with h | h | h
  · rw [r.low (not_lt.1 fun h3 => h1 ⟨h3, (r.mono h.le).trans_lt m1.1.2⟩), r'.low (not_lt.1 fun h3 => h2 ⟨h3, (r'.mono h.le).trans_lt m1.2.2⟩)]
  · exact absurd (h ▸ m1.1) h1
  · rw [r.high (not_lt.1 fun h3 => h1 ⟨m1.1.1.trans_le (r.mono h.le), h3⟩), r'.high (not_lt.1 fun h3 => h2 ⟨m1.2.1.trans_le (r'.mono h.le), h3⟩)]

/-- **Part R, first half.** For almost every critical chain and all chains with the forests after `u`. -/
theorem crit_restart (hγ : Zip.Range γ) : ∃ B : FSurf γ × FSurf γ → Chain (DBead γ 1), ∀ u : ℝ≥0, ∀ᵐ c ∂(critOut γ).map (beads γ),
    (∀ m, beads γ m = c → Mid γ B m) ∧ ∀ m₀ m', beads γ m₀ = c → Mid γ B m' → (∀ s, forestsOf γ m' s = Sk31.shiftForest u (forestsOf γ m₀ s)) →
      ∃ φ φ', Welding γ m₀ (forestsOf γ m₀) φ ∧ Welding γ m' (forestsOf γ m') φ' ∧ ∀ k, (m' k).isSome → Inside γ u m₀ m' φ φ' k := by
  have hc : 0 < Lev.cStable (4 / γ ^ 2) := Pf.S27_F1.cStable_pos (index_range hγ)
  obtain ⟨β, κ, B, R, hκ, -, -, H⟩ := restart_ae hγ
  refine ⟨B, fun u => ?_⟩
  filter_upwards [(H u).2.2] with c ⟨h, η, block, emb, mark, z, ℓ, T, e, K⟩
  refine ⟨fun m hm => K.can.mid m (hm.trans e.symm), fun m₀ m' hm₀ hM hF => ?_⟩
  have h1 := (S05M5.psi_spec K.canT.neat).1
  have h2 := K.canT.mid _ h1
  have h3 := K.forests hκ hc (hm₀.trans e.symm) h1
  have h4 : beads γ m' = R (afterC T z) := by
    rw [← hM.back, hF .left, hF .right, ← h3 .left, ← h3 .right, h2.back, h1]
  exact K.bead_map hκ hc (hm₀.trans e.symm) h4

/-! ## The sample -/

open MoT.Zip

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h h' : Ω → HField} {c c' : Ω → Curve}

theorem mid_law (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) :
    HasLawOn P (fun ω => beads γ (mid γ (one (h ω, c ω)))) ((critOut γ).map (beads γ)) := by
  have h0 := S33J1.range_mem hγ
  have hcr := S33J1.crit_nonpos hγ
  obtain ⟨c1, -⟩ := MoT.S28C4.n28_C4 γ 0 0 h0 hcr hcr
  have h1 := HasLawOn.trans' (one_law hγ H) c1
  refine HasLawOn.trans' h1 (g := fun x => x.2.1) ⟨(measurable_fst.comp measurable_snd).aemeasurable, ?_⟩
  show Measure.map (Prod.fst ∘ Prod.snd) _ = _
  have : IsProbabilityMeasure ((critOut γ).map (beads γ)) := inferInstance
  rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

/-- What part R uses of the lines of the two forests. -/
theorem ae_line (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) : ∀ᵐ ω ∂P, ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
    OneVisit (forestOf γ (h ω, c ω)) (Lev.lineTime (forestOf γ (h ω, c ω) .left).path y) := by
  filter_upwards [S29N1.ae_pair hγ H (S29N2.single_visits hγ).2.2.1] with ω hω
  simp only [S29N1.pairOf_forest] at hω
  exact (hω .left).mono fun y hy => hy.1

/-- **The beads of the middle of `x'` lie in the beads of the middle of `x`**, for all gluings of the forests. -/
theorem ae_inside (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) (H' : Zip.Setting γ P h' c') (u : ℝ≥0)
    (hF : ∀ᵐ ω ∂P, ∀ e, Zip.forestOf γ (h' ω, c' ω) e = Sk31.shiftForest u (Zip.forestOf γ (h ω, c ω) e)) :
    ∀ᵐ ω ∂P, (Fair (forestOf γ (h ω, c ω)) ∧ Fair (forestOf γ (h' ω, c' ω))) ∧
      ∀ φ φ', Welding γ (mid γ (one (h ω, c ω))) (forestOf γ (h ω, c ω)) φ →
        Welding γ (mid γ (one (h' ω, c' ω))) (forestOf γ (h' ω, c' ω)) φ' →
          ∀ k, (mid γ (one (h' ω, c' ω)) k).isSome → Inside γ u (mid γ (one (h ω, c ω))) (mid γ (one (h' ω, c' ω))) φ φ' k := by
  have hc : 0 < Lev.cStable (4 / γ ^ 2) := Pf.S27_F1.cStable_pos (index_range hγ)
  obtain ⟨B, K⟩ := crit_restart hγ
  filter_upwards [HasLawOn.ae (mid_law hγ H) (K u), HasLawOn.ae (mid_law hγ H') (K u), hF, ae_line hγ H, ae_line hγ H'] with ω h1 h2 h3 h4 h5
  have M := h1.1 _ rfl
  have M' := h2.1 _ rfl
  refine ⟨⟨M.fair, M'.fair⟩, fun φ φ' W W' k hk => ?_⟩
  obtain ⟨ψ, ψ', V, V', h6⟩ := h1.2 _ _ rfl M' h3
  obtain ⟨j, n, n', p, p', ρ, a1, a2, a3, a4, a5⟩ := h6 k hk
  refine ⟨j, n, n', p, p', ρ, a1, a2, a3, a4, ?_⟩
  have e1 := spot_unique hc M.fair h4 W V M.ends (k := j) (by rw [a1]; rfl)
  have e2 := spot_unique hc M'.fair h5 W' V' M'.ends hk
  intro v w hw hv
  have := a5 v w hw (by rw [← hv]; exact (congrFun e2 v).symm)
  rw [← this]; exact congrFun e1 _

end MoT.S31B1
