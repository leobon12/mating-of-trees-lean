import MoT.Pf.S19_N19_8fb
import MoT.Pf.S19_N19_U
import MoT.Pf.S17_N1
import MoT.Pf.S17_N17_3
import MoT.SrfCut
import IGBlueprint.CounterBands

/-!
# 19.N19.8 (F): the filling of a component

Almost surely, for both halves of the contour at time `0`, every component and every chart of it with a filling `b`:
`b` visits `∞` only at its end, it starts on both rays, and each of its two filled initial segments on the boundary is
positive at positive times and has points arbitrarily near its end which are not visited again.

The visit of almost every real point once is `S19_N19_8fo.n19_8_once`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Sfc IGBlueprint.Lib.N36_2Fin

namespace MoT.Pf.S19_N19_8fill

open MoT.Pf.S19_N19_8f

/-! ### The words of the statement -/

/-- `b` is the filling of the component `V` in the chart `f`, read from the curve `A`: a curve in the closed half-plane from
`0` to `∞` which covers it and whose image is the traversal of `V` by `A`. The words of `IsBlock` for the curve alone. -/
def BlockChart (A : Curve) (V : Region) (f : SphereMap) (b : Curve) : Prop :=
  (∃ x y, ChordChart f V x y) ∧ b.start = pt 0 ∧ b.finish = pole ∧ b.trace = closure half ∧ b.map f = A.inBlock V

/-- The lengths `r` for which the boundary segment `[0, σ r]` is filled by `b` up to time `u`. -/
def axisSet (b : Curve) (u : ℝ) (σ : Side) : Set ℝ :=
  {r | 0 ≤ r ∧ ∀ r' ∈ Icc 0 r, realPt (σ.sign * r') ∈ b.run '' Icc 0 u}

/-- The end `X_σ(u)` of the largest filled initial segment on the `σ` side. -/
def axisEnd (b : Curve) (u : ℝ) (σ : Side) : ℝ := sSup (axisSet b u σ)

/-- The chart side which is mapped to the `i` side of the component of the half `e`. -/
def chartSide (e i : Side) : Side := e.select i.opp i

/-! ### A change of the clock of the contour -/

theorem past_retime (c : Contour) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0) (e : Side) :
    halfImage (retime c τ) 0 e = halfImage c 0 e := by
  have h1 : τ '' Iic 0 = Iic 0 := by rw [τ.image_Iic, h0]
  have h2 : τ '' Ici 0 = Ici 0 := by rw [τ.image_Ici, h0]
  have p : past (retime c τ) 0 = past c 0 := by
    show (c.η ∘ τ) '' Iic 0 = c.η '' Iic 0
    rw [image_comp, h1]
  have q : future (retime c τ) 0 = future c 0 := by
    show (c.η ∘ τ) '' Ici 0 = c.η '' Ici 0
    rw [image_comp, h2]
  unfold halfImage
  rw [p, q]

/-- The clock of the outward curve which corresponds to the clock `G` of the half line. -/
def lift (G : ℝ → ℝ) (u : unitInterval) : ℝ :=
  if (u : ℝ) < 1 then G ((u : ℝ) / (1 - u)) / (1 + G ((u : ℝ) / (1 - u))) else 1

theorem outward_retime (c : Contour) (hc : c.proper) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0) (e : Side) :
    outward (retime c τ) 0 e = outward c 0 e := by
  set G : ℝ → ℝ := fun y => e.sign * τ (e.sign * y) with hG
  set G' : ℝ → ℝ := fun y => e.sign * τ.symm (e.sign * y) with hG'
  have ss := MoT.Pf.S19_N19_U.sign_sq e
  have cancel : ∀ y : ℝ, e.sign * (e.sign * y) = y := fun y => by rw [← mul_assoc, ss, one_mul]
  have GG' : ∀ y, G (G' y) = y := fun y => by
    simp only [hG, hG', cancel, OrderIso.apply_symm_apply]
  have G'G : ∀ y, G' (G y) = y := fun y => by
    simp only [hG, hG', cancel, OrderIso.symm_apply_apply]
  have Gm : StrictMono G := fun a b hab => by
    cases e
    · simp only [hG, Side.sign]
      have : τ (-1 * b) < τ (-1 * a) := τ.strictMono (by linarith)
      linarith
    · simpa only [hG, Side.sign, one_mul] using τ.strictMono hab
  have G'm : StrictMono G' := fun a b hab => by
    by_contra hn
    have := Gm.monotone (not_lt.1 hn)
    rw [GG', GG'] at this
    exact absurd this (not_le.2 hab)
  have G0 : G 0 = 0 := by simp only [hG, mul_zero, h0]
  have G'0 : G' 0 = 0 := by
    have := G'G 0
    rwa [G0] at this
  have rn : ∀ u : unitInterval, (u : ℝ) < 1 → 0 ≤ (u : ℝ) / (1 - u) := fun u hu =>
    div_nonneg u.2.1 (by linarith)
  have mem : ∀ H : ℝ → ℝ, StrictMono H → H 0 = 0 → ∀ u : unitInterval, lift H u ∈ unitInterval := by
    intro H Hm H0 u
    unfold lift
    split_ifs with hu
    · have h1 : 0 ≤ H ((u : ℝ) / (1 - u)) := H0 ▸ Hm.monotone (rn u hu)
      exact ⟨div_nonneg h1 (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  set ψ : unitInterval → unitInterval := fun u => ⟨lift G u, mem G Gm G0 u⟩ with hψ
  set ψ' : unitInterval → unitInterval := fun u => ⟨lift G' u, mem G' G'm G'0 u⟩ with hψ'
  have val : ∀ H : ℝ → ℝ, StrictMono H → H 0 = 0 → ∀ u : unitInterval, (u : ℝ) < 1 →
      lift H u < 1 ∧ lift H u / (1 - lift H u) = H ((u : ℝ) / (1 - u)) := by
    intro H Hm H0 u hu
    have h1 : 0 ≤ H ((u : ℝ) / (1 - u)) := H0 ▸ Hm.monotone (rn u hu)
    have h2 : 0 < 1 + H ((u : ℝ) / (1 - u)) := by linarith
    have e1 : lift H u = H ((u : ℝ) / (1 - u)) / (1 + H ((u : ℝ) / (1 - u))) := ite_eq_left hu
    refine ⟨by rw [e1, div_lt_one h2]; linarith, ?_⟩
    rw [e1]
    field_simp
    ring
  have top : ∀ H : ℝ → ℝ, ∀ u : unitInterval, ¬ (u : ℝ) < 1 → lift H u = 1 := fun H u hu => ite_eq_right hu
  have inv : ∀ (H H' : ℝ → ℝ), StrictMono H → H 0 = 0 → ∀ (H'm : StrictMono H') (H'0 : H' 0 = 0), (∀ y, H (H' y) = y) →
      ∀ u : unitInterval, lift H ⟨lift H' u, mem H' H'm H'0 u⟩ = u := by
    intro H H' Hm H0 H'm H'0 HH' u
    by_cases hu : (u : ℝ) < 1
    · obtain ⟨a1, a2⟩ := val H' H'm H'0 u hu
      have h1 : (0 : ℝ) < 1 - u := by linarith
      have step : ∀ v : unitInterval, (v : ℝ) < 1 → (v : ℝ) / (1 - v) = H' ((u : ℝ) / (1 - u)) → lift H v = u := by
        intro v hv e2
        have e3 : lift H v = H ((v : ℝ) / (1 - v)) / (1 + H ((v : ℝ) / (1 - v))) := ite_eq_left hv
        rw [e3, e2, HH']
        field_simp
        ring
      exact step _ a1 a2
    · have h1 : (u : ℝ) = 1 := le_antisymm u.2.2 (not_lt.1 hu)
      rw [top H _ (by show ¬ lift H' u < 1; rw [top H' u hu]; exact lt_irrefl 1), h1]
  have right : Function.RightInverse ψ' ψ := fun u => Subtype.ext (inv G G' Gm G0 G'm G'0 GG' u)
  have mono : StrictMono ψ := by
    intro a b hab
    have ha : (a : ℝ) < 1 := lt_of_lt_of_le hab b.2.2
    refine Subtype.coe_lt_coe.1 (show lift G a < lift G b from ?_)
    by_cases hb : (b : ℝ) < 1
    · have h1 : 0 ≤ G ((a : ℝ) / (1 - a)) := G0 ▸ Gm.monotone (rn a ha)
      have h2 : G ((a : ℝ) / (1 - a)) < G ((b : ℝ) / (1 - b)) := by
        refine Gm ?_
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        have : (a : ℝ) < b := hab
        nlinarith
      unfold lift
      rw [ite_eq_left ha, ite_eq_left hb, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [top G b hb]
      exact (val G Gm G0 a ha).1
  set φ : unitInterval ≃o unitInterval := mono.orderIsoOfRightInverse ψ ψ' right with hφ
  set F : RawCurve := ⟨fun u => MoT.Pf.S19_N19_U.outFun c 0 e u, MoT.Pf.S19_N19_U.continuous_outFun hc 0 e⟩ with hF
  have key : ∀ u : unitInterval, MoT.Pf.S19_N19_U.outFun (retime c τ) 0 e u = F (φ u) := by
    intro u
    show _ = MoT.Pf.S19_N19_U.outFun c 0 e (lift G u)
    unfold MoT.Pf.S19_N19_U.outFun
    by_cases hu : (u : ℝ) < 1
    · obtain ⟨a1, a2⟩ := val G Gm G0 u hu
      rw [ite_eq_left hu, ite_eq_left a1, zero_add, zero_add]
      show pt (c.η (τ (e.sign * u / (1 - u)))) = pt (c.η (e.sign * lift G u / (1 - lift G u)))
      rw [mul_div_assoc e.sign (lift G u), a2]
      simp only [hG, cancel, mul_div_assoc]
    · rw [ite_eq_right hu, top G u hu, ite_eq_right (lt_irrefl (1 : ℝ))]
  set F' : RawCurve := ⟨fun u => F (φ u), F.continuous.comp φ.continuous⟩ with hF'
  have a1 : outward (retime c τ) 0 e = Curve.ofRaw F' :=
    IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => (key u).symm
  have a2 : outward c 0 e = Curve.ofRaw F := IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl
  rw [a1, a2]
  exact Quot.sound (IGBlueprint.Lib.N1_2.matchCost_eq_zero_of φ fun _ => rfl)

/-! ### What a good curve does -/

theorem real_mem (x : ℝ) : realPt x ∈ closure half := IGBlueprint.Lib.N9_8.realPt_mem_closure_half x

/-- A compact set of the sphere which misses `0` misses a segment of each ray at `0`. -/
theorem near_zero (σ : Side) {S : Set Sph} (hS : IsCompact S) (h0 : pt 0 ∉ S) :
    ∃ ρ > 0, ∀ r ∈ Icc 0 ρ, realPt (σ.sign * r) ∉ S := by
  have hc : Continuous fun r : ℝ => realPt (σ.sign * r) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have h1 : (fun r : ℝ => realPt (σ.sign * r)) ⁻¹' Sᶜ ∈ 𝓝 (0 : ℝ) := by
    refine hc.continuousAt.preimage_mem_nhds (hS.isClosed.isOpen_compl.mem_nhds ?_)
    have e : realPt (σ.sign * 0) = pt 0 := by
      rw [mul_zero]; rfl
    rw [e]; exact h0
  obtain ⟨ρ, hρ, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  refine ⟨ρ, hρ, fun r hr => h2 ?_⟩
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_of_nonneg hr.1]
  exact hr.2

/-- A compact set of the sphere which misses `∞` misses the far part of each ray. -/
theorem far (σ : Side) {S : Set Sph} (hS : IsCompact S) (h0 : pole ∉ S) :
    ∃ M : ℝ, ∀ r, 0 ≤ r → realPt (σ.sign * r) ∈ S → r ≤ M := by
  have h1 : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' S) := by
    have h2 := ((OnePoint.isOpen_iff_of_mem (s := (Sᶜ : Set (OnePoint ℂ))) h0).1 hS.isClosed.isOpen_compl).2
    rwa [preimage_compl, compl_compl] at h2
  obtain ⟨M, hM⟩ := h1.isBounded.exists_norm_le
  refine ⟨M, fun r hr h => ?_⟩
  have h3 := hM ((σ.sign * r : ℝ) : ℂ) h
  have h4 : |σ.sign| = 1 := by cases σ <;> simp [Side.sign]
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_mul, h4, one_mul, abs_of_nonneg hr] at h3

theorem sign_ne (σ : Side) : σ.sign ≠ 0 := by cases σ <;> norm_num [Side.sign]

theorem good_clauses {b : Curve} (hb : Good b) (h0 : b.start = pt 0) (htr : b.trace = closure half) :
    b.times pole = {1} ∧ RayStart b ∧ (∀ (σ : Side), ∀ u ∈ Ioo (0 : ℝ) 1, 0 < axisEnd b u σ) ∧
      ∀ (σ : Side), ∀ u ∈ Ioo (0 : ℝ) 1, ∀ r₁, 0 ≤ r₁ → r₁ < axisEnd b u σ →
        ∃ r ∈ Ioo r₁ (axisEnd b u σ), realPt (σ.sign * r) ∉ b.run '' Icc u 1 := by
  have hcont : Continuous b.run := cont b
  have at0 : ∀ t ∈ unitInterval, b.run t = pt 0 → t = 0 := fun t ht h => by
    have h1 : t ∈ b.times (pt 0) := ⟨ht, h⟩
    rw [hb.2.1] at h1; exact h1
  have atpole : ∀ t ∈ unitInterval, b.run t = pole → t = 1 := fun t ht h => by
    have h1 : t ∈ b.times pole := ⟨ht, h⟩
    rw [hb.1] at h1; exact h1
  have visited : ∀ x : ℝ, ∃ t ∈ unitInterval, b.run t = realPt x := fun x => by
    have h1 : realPt x ∈ b.trace := by rw [htr]; exact real_mem x
    exact h1
  -- the part after a positive time stays away from `0`
  have late : ∀ (σ : Side) (u : ℝ), 0 < u → ∃ ρ > 0, ∀ r ∈ Icc 0 ρ, realPt (σ.sign * r) ∉ b.run '' Icc u 1 := by
    intro σ u hu
    refine near_zero σ (isCompact_Icc.image hcont) ?_
    rintro ⟨t, ht, h⟩
    have := at0 t ⟨hu.le.trans ht.1, ht.2⟩ h
    linarith [ht.1]
  have bdd : ∀ (σ : Side) (u : ℝ), u < 1 → BddAbove (axisSet b u σ) := by
    intro σ u hu
    have h1 : pole ∉ b.run '' Icc 0 u := by
      rintro ⟨t, ht, h⟩
      have := atpole t ⟨ht.1, ht.2.trans hu.le⟩ h
      linarith [ht.2]
    obtain ⟨M, hM⟩ := far σ (isCompact_Icc.image hcont) h1
    exact ⟨M, fun r hr => hM r hr.1 (hr.2 r ⟨hr.1, le_rfl⟩)⟩
  refine ⟨hb.1, ?_, ?_, ?_⟩
  · intro σ ε hε
    have hδ : 0 < min ε 1 / 2 := half_pos (lt_min hε one_pos)
    obtain ⟨ρ, hρ, h1⟩ := late σ _ hδ
    obtain ⟨t, ht, h2⟩ := visited (σ.sign * ρ)
    have h3 : t < min ε 1 / 2 := by
      by_contra hn
      exact h1 ρ ⟨hρ.le, le_rfl⟩ ⟨t, ⟨not_lt.1 hn, ht.2⟩, h2⟩
    have h4 : t ≠ 0 := fun h => by
      rw [h] at h2
      have h5 : pt ((σ.sign * ρ : ℝ) : ℂ) = pt 0 := h2.symm.trans h0
      have h6 := OnePoint.coe_injective h5
      rw [Complex.ofReal_eq_zero] at h6
      exact mul_ne_zero (sign_ne σ) hρ.ne' h6
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 h4.symm, h3.trans (half_lt_self (lt_min hε one_pos))⟩, ?_⟩
    rw [h2]
    refine ⟨σ.sign * ρ, ?_, rfl⟩
    show 0 < σ.sign * (σ.sign * ρ)
    rw [← mul_assoc, MoT.Pf.S19_N19_U.sign_sq, one_mul]
    exact hρ
  · intro σ u hu
    obtain ⟨ρ, hρ, h1⟩ := late σ u hu.1
    have h2 : ρ ∈ axisSet b u σ := by
      refine ⟨hρ.le, fun r hr => ?_⟩
      obtain ⟨t, ht, h3⟩ := visited (σ.sign * r)
      refine ⟨t, ⟨ht.1, ?_⟩, h3⟩
      by_contra hn
      exact h1 r hr ⟨t, ⟨(not_le.1 hn).le, ht.2⟩, h3⟩
    exact hρ.trans_le (le_csSup (bdd σ u hu.2) h2)
  · intro σ u hu r₁ hr₁ hlt
    by_contra hn
    push Not at hn
    have ae1 : ∀ᵐ r : ℝ, ∃! t, t ∈ b.times (realPt (σ.sign * r)) := by
      have h1 := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (sign_ne σ)).ae hb.2.2
      exact h1
    have at_u : ∀ r ∈ Ioo r₁ (axisEnd b u σ), (∃! t, t ∈ b.times (realPt (σ.sign * r))) →
        realPt (σ.sign * r) = b.run u := by
      intro r hr h1
      obtain ⟨t, ht, t_unique⟩ := h1
      obtain ⟨t2, ht2, h2⟩ := hn r hr
      have hne : (axisSet b u σ).Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty] at he
        have : axisEnd b u σ = 0 := by unfold axisEnd; rw [he, Real.sSup_empty]
        linarith [hr₁.trans_lt hlt]
      obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup hne hr.2
      obtain ⟨t1, ht1, h3⟩ := hs.2 r ⟨hr₁.trans hr.1.le, hrs.le⟩
      have e1 : t1 = t := t_unique t1 ⟨⟨ht1.1, ht1.2.trans hu.2.le⟩, h3⟩
      have e2 : t2 = t := t_unique t2 ⟨⟨hu.1.le.trans ht2.1, ht2.2⟩, h2⟩
      have e3 : t = u := le_antisymm (e1 ▸ ht1.2) (e2 ▸ ht2.1)
      rw [← e3]; exact ht.2.symm
    have pick : ∀ a : ℝ, a < axisEnd b u σ →
        ∃ r ∈ Ioo a (axisEnd b u σ), ∃! t, t ∈ b.times (realPt (σ.sign * r)) := by
      intro a ha
      have h1 : volume (Ioo a (axisEnd b u σ)) ≠ 0 := by
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.2 (sub_pos.2 ha)).ne'
      have : NeBot (ae (volume.restrict (Ioo a (axisEnd b u σ)))) :=
        ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
      exact ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae ae1)).exists
    obtain ⟨r, hr, h1⟩ := pick r₁ hlt
    obtain ⟨r', hr', h2⟩ := pick r hr.2
    have h3 := (at_u r hr h1).trans (at_u r' ⟨hr.1.trans hr'.1, hr'.2⟩ h2).symm
    have h4 := OnePoint.coe_injective h3
    rw [Complex.ofReal_inj] at h4
    exact hr'.1.ne (mul_left_cancel₀ (sign_ne σ) h4)

/-! ### The filling of a component -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- **19.N19.8, the filling.** Almost surely, for both halves, every component and every chart of it with its filling `b`:
(a) the end `∞` is visited once, at the end; (b) `b` starts on both rays; (e) each filled initial segment has positive length
at positive times, and arbitrarily near its end there are points not visited after `u`. -/
theorem n19_8_filling (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
        BlockChart (outward η 0 e) V f b →
        b.times pole = {1} ∧ RayStart b ∧ (∀ (σ : Side), ∀ u ∈ Ioo (0 : ℝ) 1, 0 < axisEnd b u σ) ∧
          ∀ (σ : Side), ∀ u ∈ Ioo (0 : ℝ) 1, ∀ r₁, 0 ≤ r₁ → r₁ < axisEnd b u σ →
            ∃ r ∈ Ioo r₁ (axisEnd b u σ), realPt (σ.sign * r) ∉ b.run '' Icc u 1 := by
  obtain ⟨r, hrm, hr, hlaw⟩ := MoT.Pf.S19_N19_2.fillings γ hγ P h ξ hC
  have hk : flowing (γ ^ 2) := ⟨pow_pos hγ.1 2, by nlinarith [hγ.1, hγ.2]⟩
  have hZ : AEMeasurable (fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => beads γ (r e x))) P := by
    refine (hC.field.1.prodMk ?_).prodMk (aemeasurable_pi_iff.2 fun e => ?_)
    · exact (MoT.Pf.S19_N19_2.rootWalks_spec hk).1.comp_aemeasurable hC.curve.1
    · exact (measurable_beads γ 1).comp_aemeasurable (hrm e)
  have hgood := beads_good γ hγ P h ξ hC r hZ hlaw
  have hballs := ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ MoT.Pf.S17_N1.n17_1_balls γ hγ)
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hballs, hr, hgood] with x hx hbx hrx hgx
  intro η e V f b hV hb
  obtain ⟨-, hp, hs, -, -, τ, -, hτ0, hξ⟩ := hx
  have hbη : ∀ s t : ℝ, s < t → ∃ z, ∃ ρ > 0, η.η ⁻¹' Metric.ball z ρ ⊆ Ioo s t := by
    intro s t hst
    obtain ⟨z, ρ, hρ, hsub⟩ := hbx.1 (τ.symm s) (τ.symm t) (τ.symm.strictMono hst)
    refine ⟨z, ρ, hρ, fun u hu => ?_⟩
    have h1 : τ.symm u ∈ Ioo (τ.symm s) (τ.symm t) := by
      refine hsub ?_
      show (ξ x).η (τ.symm u) ∈ Metric.ball z ρ
      rw [hξ]
      show η.η (τ (τ.symm u)) ∈ Metric.ball z ρ
      rw [τ.apply_symm_apply]
      exact hu
    exact ⟨τ.symm.lt_iff_lt.1 h1.1, τ.symm.lt_iff_lt.1 h1.2⟩
  have eA : outward (ξ x) 0 e = outward η 0 e := by rw [hξ]; exact outward_retime η hp τ hτ0 e
  have eW : halfImage (ξ x) 0 e = halfImage η 0 e := by rw [hξ]; exact past_retime η τ hτ0 e
  obtain ⟨Vs, h1, h2⟩ := hrx e
  obtain ⟨n, ⟨hn, hVn⟩, -⟩ := h2 V (by rw [eW]; exact hV)
  obtain ⟨⟨l, p⟩, hlp⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨-, -, hbl⟩ := h1 n l p hlp
  rw [hVn, eA] at hbl
  have hpg : Good (p.2 0) := hgx e n l p hlp
  have hpole : pole ∉ V := by
    obtain ⟨z, -, hz⟩ := hV
    intro hmem
    rw [hz] at hmem
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hmem
    exact OnePoint.coe_ne_infty w hw
  have htrace := MoT.Pf.S19_N19_U.trace_inBlock hbl
  have hent := MoT.Pf.S19_N19_U.enters_inBlock hp hs hbη 0 e htrace
  obtain ⟨f', x', y', hf', -, p0, p1, pt', pm⟩ := hbl
  obtain ⟨⟨x₁, y₁, hf⟩, b0, b1, bt, bm⟩ := hb
  obtain ⟨v, hv, -, hbv⟩ := MoT.Pf.S19_N19_U.chart_unique hf'.1 hf.1 hpole p0 p1 pt' b0 b1 bt
    (pm.trans bm.symm) (fun G hG => hent G (hG.trans bm))
  have hbg : Good b := by
    rw [hbv, dil_mulChart]
    exact good_dil (inv_pos.2 hv) hpg
  exact good_clauses hbg b0 bt

end MoT.Pf.S19_N19_8fill
