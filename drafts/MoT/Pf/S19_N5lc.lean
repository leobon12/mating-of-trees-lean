/-
19.N19.5: an arc `α` in the closed half plane whose image under a conformal map `f` is the part of a curve `B` up to a time
`M` is, up to the two parametrisations, that part of `B`: there are monotone changes of time in both directions, which are
inverse to each other where `B` runs in the domain `V` of the map.
-/
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Window
import MoT.Pf.S19_N5rb

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex IGBlueprint
open scoped Real

namespace MoT.Pf.S19_N5lc

open MoT IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N4_3Rep

local notation "I₀" => unitInterval

theorem reparc (f : SphereMap) (V : Region) (hf : Extended f half V) (hpole : pole ∉ V) (B α : Curve) (M : ℝ)
    (hM : M ∈ Ioo (0 : ℝ) 1) (hα : α.trace ⊆ closure half) (hmap : α.map f = B.part 0 M)
    (hne : ∃ s ∈ Icc (0 : ℝ) M, B.run s ≠ B.run 0) :
    ∃ Ψ σ : ℝ → ℝ, Continuous Ψ ∧ Monotone Ψ ∧ (∀ t, Ψ t ∈ Icc 0 M) ∧ Monotone σ ∧ StrictMonoOn σ (Ioo 0 M) ∧
      MapsTo σ (Ioo 0 M) (Ioo 0 1) ∧ (∀ t ∈ I₀, f (α.run t) = B.run (Ψ t)) ∧
      (∀ t ∈ I₀, B.run (Ψ t) ∈ V → σ (Ψ t) = t) ∧ (∀ s ∈ Icc 0 M, Ψ (σ s) = s) ∧
      (∀ s ∈ Ioo 0 M, B.run s ∈ V → ContinuousAt σ s) ∧ (∀ s, σ s ∈ I₀) := by
  have hαI : ∀ t ∈ I₀, α.run t ∈ closure half := fun t ht => hα ⟨t, ht, rfl⟩
  have hcont : Continuous (fun t : I₀ => f (α.run t)) :=
    hf.2.comp_continuous ((IGBlueprint.Lib.N17_2Window.continuous_run α).comp continuous_subtype_val)
      (fun t => hαI t t.2)
  set p : RawCurve := ⟨fun t : I₀ => f (α.run t), hcont⟩ with hp
  have hpa : ∀ t : I₀, p t = f (α.run t) := fun _ => rfl
  have hc : B.part 0 M = Curve.ofRaw p := by
    rw [← hmap]; exact IGBlueprint.Lib.N17_2Chart.ofFun_eq (fun u => rfl)
  have htr : range p = B.run '' Icc 0 M := by
    rw [← IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw p, ← hc,
      IGBlueprint.Lib.N15_1.trace_part B le_rfl hM.1.le hM.2.le]
  have hnc : ¬ ∀ t : I₀, p t = p 0 := by
    intro h
    have hr : ∀ s ∈ Icc (0 : ℝ) M, B.run s = p 0 := fun s hs => by
      have : B.run s ∈ range p := htr ▸ mem_image_of_mem _ hs
      obtain ⟨t, ht⟩ := this
      rw [← ht, h t]
    obtain ⟨s, hs, hsn⟩ := hne
    exact hsn ((hr s hs).trans (hr 0 ⟨le_rfl, hM.1.le⟩).symm)
  have hL : 0 < Curve.clock p 1 := by
    refine lt_of_le_of_ne (clock_nonneg p 1) fun h => hnc fun t => ?_
    have h1 : Curve.clock p 0 = Curve.clock p t := by
      refine le_antisymm (clock_mono p t.2.1) ?_
      rw [clock_zero, h]; exact clock_mono p t.2.2
    exact (eq_of_clock_eq p t.2.1 h1).symm
  have hrun : ∀ t : I₀, p t = B.run (M * (Phi p t : ℝ)) := fun t => by
    rw [← part_run B ⟨hM.1.le, hM.2.le⟩ (Phi p t).2, hc, IGBlueprint.Lib.N1_2.run_eq_rep, rep_ofRaw_Phi hL]
  -- where the curve is in `V`, the clock separates the times
  have hinj : ∀ a b : I₀, a ≤ b → Phi p a = Phi p b → p a ∈ V → a = b := by
    intro a b hab hΦ hV
    have hpc : ∀ u : I₀, a ≤ u → u ≤ b → p u = p a := fun u h1 h2 => const_of_Phi_eq hL hab hΦ ⟨h1, h2⟩
    have hhalf : ∀ u : I₀, a ≤ u → u ≤ b → α.run u ∈ half := fun u h1 h2 =>
      MoT.Pf.S19_N5rb.mem_half_of_mem hpole hf (hαI u u.2) (by rw [← hpa, hpc u h1 h2]; exact hV)
    have hαc : ∀ u : I₀, a ≤ u → u ≤ b → α.run u = α.run a := fun u h1 h2 =>
      hf.1.2.2.1.injOn (hhalf u h1 h2) (hhalf a le_rfl hab) (by rw [← hpa, ← hpa, hpc u h1 h2])
    set r := α.rep with hr
    have hrr : ∀ u : I₀, α.run u = r u := fun u => IGBlueprint.Lib.N1_2.run_eq_rep α u
    have hrc : ∀ u : I₀, a ≤ u → u ≤ b → r u = r a := fun u h1 h2 => by
      rw [← hrr, ← hrr, hαc u h1 h2]
    have htv : ∀ δ : ℝ, 0 < δ → Curve.truncatedVariation r b δ = Curve.truncatedVariation r a δ := by
      intro δ hδ
      refine le_antisymm ?_ (tv_mono r hab hδ)
      have h := tv_le_add r hab hδ (le_refl (0 : ℝ))
        (fun x y x1 x2 y1 y2 => by rw [hrc x x1 x2, hrc y y1 y2, IGBlueprint.Lib.N1_2.sdist_self]; exact hδ)
        (fun y y1 y2 => by rw [hrc y y1 y2, IGBlueprint.Lib.N1_2.sdist_self])
      simpa using h
    have hcl : Curve.clock r b = Curve.clock r a := by
      rw [clock_eq, clock_eq]
      refine tsum_congr fun n => ?_
      unfold term IGBlueprint.Lib.N4_3Rep.tv
      rw [htv _ (dn_pos n)]
    have hcs : ∀ u : I₀, Curve.clock r u = (u : ℝ) * Curve.clock r 1 :=
      IGBlueprint.Lib.CurveRepMeasurable.cs_iff.1 (IGBlueprint.Lib.CurveRepMeasurable.rep_mem α)
    rw [hcs a, hcs b] at hcl
    by_contra hab'
    have h0 : Curve.clock r 1 = 0 := by
      by_contra h
      exact hab' (Subtype.ext (mul_right_cancel₀ h hcl).symm)
    refine hnc fun t => ?_
    have h1 : ∀ u : I₀, r u = r 0 := fun u => by
      refine (eq_of_clock_eq r u.2.1 ?_).symm
      rw [hcs u, clock_zero, h0, mul_zero]
    rw [hpa, hpa, hrr, hrr, h1 t]
  set Ψ : ℝ → ℝ := fun t => M * (Phi p (projIcc 0 1 zero_le_one t) : ℝ) with hΨ
  set σ : ℝ → ℝ := fun s => (sec p hL (projIcc 0 1 zero_le_one (s / M)) : ℝ) with hσ
  have hΨI : ∀ t : I₀, Ψ t = M * (Phi p t : ℝ) := fun t => by
    simp only [hΨ]; rw [projIcc_val zero_le_one t]
  have hΨc : Continuous Ψ :=
    continuous_const.mul (continuous_subtype_val.comp ((Phi_continuous p).comp continuous_projIcc))
  have hΨm : Monotone Ψ := fun a b h =>
    mul_le_mul_of_nonneg_left (Phi_mono p (monotone_projIcc zero_le_one h)) hM.1.le
  have hΨr : ∀ t, Ψ t ∈ Icc 0 M := fun t =>
    ⟨mul_nonneg hM.1.le (Phi p _).2.1, mul_le_of_le_one_right hM.1.le (Phi p _).2.2⟩
  have hσm : Monotone σ := fun a b h =>
    sec_mono p hL (monotone_projIcc zero_le_one (div_le_div_of_nonneg_right h hM.1.le))
  have hΨσ : ∀ s ∈ Icc 0 M, Ψ (σ s) = s := by
    intro s hs
    have hsM : s / M ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hM.1.le, (div_le_one hM.1).2 hs.2⟩
    have h := hΨI (sec p hL (projIcc 0 1 zero_le_one (s / M)))
    rw [Phi_sec, projIcc_of_mem zero_le_one hsM] at h
    show Ψ (sec p hL (projIcc 0 1 zero_le_one (s / M)) : ℝ) = s
    rw [projIcc_of_mem zero_le_one hsM]
    exact h.trans (mul_div_cancel₀ s hM.1.ne')
  have hσΨ : ∀ t ∈ I₀, B.run (Ψ t) ∈ V → σ (Ψ t) = t := by
    intro t ht hV
    have hVp : p ⟨t, ht⟩ ∈ V := by rw [hrun ⟨t, ht⟩, ← hΨI]; exact hV
    set a := sec p hL (Phi p ⟨t, ht⟩) with ha
    have hΦ : Phi p a = Phi p ⟨t, ht⟩ := Phi_sec p hL _
    have hat : a = ⟨t, ht⟩ := by
      rcases le_total a ⟨t, ht⟩ with h | h
      · refine hinj _ _ h hΦ ?_
        rw [eq_of_Phi_eq p hL hΦ]; exact hVp
      · exact (hinj _ _ h hΦ.symm hVp).symm
    have e : Ψ t / M = (Phi p ⟨t, ht⟩ : ℝ) := by
      rw [show Ψ t = M * (Phi p ⟨t, ht⟩ : ℝ) from hΨI ⟨t, ht⟩, mul_div_cancel_left₀ _ hM.1.ne']
    simp only [hσ]
    rw [e, projIcc_val zero_le_one, ← ha, hat]
  have hσI : ∀ s, σ s ∈ I₀ := fun s => Subtype.coe_prop _
  refine ⟨Ψ, σ, hΨc, hΨm, hΨr, hσm, ?_, ?_, ?_, hσΨ, hΨσ, ?_, hσI⟩
  · intro a ha b hb hab
    refine lt_of_le_of_ne (hσm hab.le) fun h => hab.ne ?_
    rw [← hΨσ a (Ioo_subset_Icc_self ha), ← hΨσ b (Ioo_subset_Icc_self hb), h]
  · intro s hs
    have h := hΨσ s (Ioo_subset_Icc_self hs)
    refine ⟨lt_of_le_of_ne (hσI s).1 fun h0 => ?_, lt_of_le_of_ne (hσI s).2 fun h1 => ?_⟩
    · rw [← h0, show Ψ 0 = M * (Phi p 0 : ℝ) from hΨI 0, Phi_zero p hL] at h
      have : s = 0 := by rw [← h]; simp
      exact hs.1.ne' this
    · rw [h1, show Ψ 1 = M * (Phi p 1 : ℝ) from hΨI 1, Phi_one p hL] at h
      have : s = M := by rw [← h]; simp
      exact hs.2.ne this
  · intro t ht
    have := hrun ⟨t, ht⟩
    rw [← hΨI] at this
    exact this
  · intro s hs hV
    refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    set K : Set ℝ := Icc 0 1 \ ball (σ s) ε with hK
    have hKc : IsCompact (Ψ '' K) := (isCompact_Icc.diff isOpen_ball).image hΨc
    have hsK : s ∉ Ψ '' K := by
      rintro ⟨t, ht, hts⟩
      have h := hσΨ t ht.1 (by rw [hts]; exact hV)
      rw [hts] at h
      exact ht.2 (h ▸ mem_ball_self hε)
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hsK, Ioo_mem_nhds hs.1 hs.2] with s' h1 h2
    by_contra hn
    exact h1 ⟨σ s', ⟨hσI s', hn⟩, hΨσ s' (Ioo_subset_Icc_self h2)⟩

end MoT.Pf.S19_N5lc
