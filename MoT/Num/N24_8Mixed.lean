import MoT.Num.N24_8Order

/-!
# 24.8: the host with one end of each of two hosts

`mid E b τ`: the host with the ends `(E.a, b)`, where `b` is at `τ` in the view `A` of `E`. The view `A` of `mid E b τ` is the view `A` of `E` after the translation by `τ`, with the same
lift. `mid_bank`: it has the same bank as `E` on `V` if `Fits E b V τ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N24_8

variable {V : Set ℂ} {E E' E₁ E₂ : DiskHost} {b : ℂ} {τ : ℝ}

/-- The chart of the host `(E.a, b)`. -/
def midF (E : DiskHost) (τ : ℝ) : SphereMap := ((E.f ∘ exchange) ∘ mvS 1 τ) ∘ exchange

/-- **The host with the ends `(E.a, b)`.** -/
def mid (E : DiskHost) (b : ℂ) (τ : ℝ) : DiskHost where
  f := midF E τ
  a := E.a
  b := b
  α := fun w => liA E w - π + 2 * (localCoord (InverseOn (midF E τ) half) w).arg

theorem ext_mv {f : SphereMap} {W : Region} (h : Extended f half W) (τ : ℝ) : Extended (f ∘ mvS 1 τ) half W := by
  have hl : (0 : ℝ) < 1 := one_pos
  let S : Sph ≃ₜ Sph := (mvH hl τ).onePointCongr
  have hS : S '' half = half := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩; exact (mvS_half hl).2 hx
    · obtain ⟨y, rfl⟩ := S.surjective x
      exact ⟨y, (mvS_half hl).1 hx, rfl⟩
  refine HydroBdry.extended_comp (S := S) h hS HydroBdry.isRegion_half' fun z _ => ⟨mv 1 τ z, rfl, mv_diff z⟩

theorem midF_ext (h : E.Valid) (τ : ℝ) : Extended (midF E τ) half (onSphere dWin) := ext_exch (ext_mv (viewA h).ext τ)

theorem mvS_cl (τ : ℝ) : MapsTo (mvS 1 τ) (closure half) (closure half) := by
  have h1 : MapsTo (mvS 1 τ) half half := fun q hq => (mvS_half one_pos).2 hq
  exact h1.closure (mvS_cont one_pos)

theorem argOf_mul {a b : ℝ} {x y : ℂ} (hx : ArgOf a x) (hy : ArgOf b y) : ArgOf (a + b) (x * y) := by
  refine ⟨mul_ne_zero hx.1 hy.1, ?_⟩
  have h1 : cis (a + b) = cis a * cis b := by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, norm_mul]
  conv_lhs => rw [hx.2, hy.2]
  push_cast; ring

/-- The inverse chart of the host `(E.a, b)`. -/
theorem mid_back (h : E.Valid) (b : ℂ) (τ : ℝ) {w : ℂ} (hw : w ∈ points dWin) : (mid E b τ).back w = -(ivA E w - τ)⁻¹ := by
  have hA := viewA h
  have h1 : ivA E w - τ ∈ H := by
    have h2 : 0 < (ivA E w).im := hA.gb.mapsTo hw
    show 0 < (ivA E w - τ).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h2
  have h3 := N57_2Fin.neg_inv_mem h1
  have h4 : midF E τ (pt (-(ivA E w - τ)⁻¹)) = pt w := by
    show (E.f ∘ exchange) (mvS 1 τ (exchange (pt (-(ivA E w - τ)⁻¹)))) = pt w
    rw [N59_2Fin.exchange_of_ne (N7_1F.ne_zero_of_mem h3), neg_inv_neg_inv, mvS_pt]
    have : mv 1 τ (ivA E w - τ) = ivA E w := by unfold mv; push_cast; ring
    rw [this]; exact hA.up hw
  have h5 := (N49_2Fin.chart_ext (midF_ext h τ)).2.2.2.2.1 _ h3
  have h6 : localCoord (midF E τ) (-(ivA E w - τ)⁻¹) = w := by show value (midF E τ (pt _)) = w; rw [h4]; rfl
  rw [h6] at h5; exact h5

theorem mid_valid (h : E.Valid) (hb : (E.f ∘ exchange) (realPt τ) = pt b) : (mid E b τ).Valid := by
  have hA := viewA h
  have hx := midF_ext h τ
  have hext := N49_2Fin.chart_ext hx
  refine ⟨⟨⟨hx, ?_, ?_⟩, ?_⟩, ?_, fun w hw => ?_⟩
  · show (E.f ∘ exchange) (mvS 1 τ (exchange (pt 0))) = pt E.a
    rw [N59_2Fin.exchange_zero, mvS_pole]; exact endA h
  · show (E.f ∘ exchange) (mvS 1 τ (exchange pole)) = pt b
    rw [N59_2Fin.exchange_pole, pt_zero_eq, mvS_real, mul_zero, zero_add]; exact hb
  · exact (hA.inj.comp (mvS_inj one_pos).injOn (mvS_cl τ)).comp (N7_1C.exchange_injective.injOn) N43_3Fin.maps_exchange
  · exact (hA.cont.sub continuousOn_const).add (continuousOn_const.mul (N57_2Fin.arg_contH.comp hext.2.2.1.continuousOn hext.2.2.2.1.mapsTo))
  · have e := mid_back h b τ hw
    have h0 : (mid E b τ).back w ≠ 0 := N7_1F.ne_zero_of_mem (hext.2.2.2.1.mapsTo hw)
    have h1 : ivA E w - τ ≠ 0 := fun h => h0 (by rw [e, h, inv_zero, neg_zero])
    have h2 : HasDerivAt (ivA E) (deriv (ivA E) w) w := ((hA.gd w hw).differentiableAt (dWin.isOpen.mem_nhds hw)).hasDerivAt
    have h3 : deriv (mid E b τ).back w = deriv (ivA E) w * ((mid E b τ).back w * (mid E b τ).back w) := by
      have h4 : (mid E b τ).back =ᶠ[𝓝 w] fun v => -(ivA E v - τ)⁻¹ := Filter.eventuallyEq_of_mem (dWin.isOpen.mem_nhds hw) fun v hv => mid_back h b τ hv
      have h5 : HasDerivAt (fun v => -(ivA E v - τ)⁻¹) (-(-deriv (ivA E) w / (ivA E w - τ) ^ 2)) w := ((h2.sub_const _).inv h1).neg
      rw [h4.deriv_eq, h5.deriv, e]; field_simp
    rw [h3]
    have h6 := argOf_mul (hA.arg w hw) (argOf_mul (argOf_self h0) (argOf_self h0))
    have h7 : (mid E b τ).α w = liA E w + -π + (((mid E b τ).back w).arg + ((mid E b τ).back w).arg) := by
      show liA E w - π + 2 * ((mid E b τ).back w).arg = _; ring
    rw [h7]; exact h6

/-- **The same bank.** -/
theorem mid_bank (h : E.Valid) (hf : Fits E b V τ) (hs : SideV E.f E'.f V) : SameBank E (mid E b τ) V := by
  have key : SideV E.f (mid E b τ).f V := fun v hv => by
    obtain ⟨σ, r, -, hr, -, er, -⟩ := hs v hv
    have hr0 := N56_9Fin.ray_ne hr
    have ey : (E.f ∘ exchange) (realPt (-r⁻¹)) = pt v := by
      show E.f (exchange (realPt (-r⁻¹))) = _
      rw [N43_3Fin.exchange_realPt (neg_ne_zero.2 (inv_ne_zero hr0)), inv_neg, neg_neg, inv_inv, er]
    have hy := hf.2 v hv _ ey
    set y := -r⁻¹ with hydef
    have hyτ : y - τ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hy; exact lt_irrefl _ hy
    refine ⟨σ, r, -(y - τ)⁻¹, hr, ?_, er, ?_⟩
    · have hy0 : y ≠ 0 := neg_ne_zero.2 (inv_ne_zero hr0)
      have h1 : 0 < σ.sign * r := hr
      have h2 : r = -y⁻¹ := by rw [hydef, inv_neg, neg_neg, inv_inv]
      show 0 < σ.sign * -(y - τ)⁻¹
      have h3 : σ.sign * -(y - τ)⁻¹ = σ.sign * r * (y ^ 2 / (y * (y - τ))) := by rw [h2]; field_simp
      rw [h3]; positivity
    · show (E.f ∘ exchange) (mvS 1 τ (exchange (realPt (-(y - τ)⁻¹)))) = _
      rw [N43_3Fin.exchange_realPt (neg_ne_zero.2 (inv_ne_zero hyτ)), inv_neg, neg_neg, inv_inv, mvS_real, one_mul, sub_add_cancel]; exact ey
  intro v hv
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, r, r', hr, hr', e, e'⟩ := key v hv
    exact ⟨σ, ⟨_, ⟨r, hr, rfl⟩, e⟩, ⟨_, ⟨r', hr', rfl⟩, e'⟩⟩
  · have h1 := (arg_diff h (mid_valid h hf.1) key hv).const_mul 2
    rw [mul_zero] at h1
    refine h1.congr fun z => ?_
    show 2 * ((E.back z).arg - ((mid E b τ).back z).arg) = E.α z - (liA E z - π + 2 * ((mid E b τ).back z).arg)
    unfold liA; ring

theorem bank_trans (h : E.Valid) (h₁ : SameBank E E₁ V) (h₂ : SameBank E E₂ V) : SameBank E₁ E₂ V := fun v hv => by
  obtain ⟨⟨σ, ⟨_, ⟨r, hr, rfl⟩, e⟩, h3⟩, l₁⟩ := h₁ v hv
  obtain ⟨⟨σ', ⟨_, ⟨r', hr', rfl⟩, e'⟩, h4⟩, l₂⟩ := h₂ v hv
  have h5 : r = r' := N7_3Fin.realPt_inj (h.chart.2 (rc r) (rc r') (e.trans e'.symm))
  subst h5
  have h6 : σ = σ' := by
    have a1 : 0 < σ.sign * r := hr
    have a2 : 0 < σ'.sign * r := hr'
    cases σ <;> cases σ' <;> simp only [Side.sign] at a1 a2 <;> first | rfl | (exfalso; linarith)
  subst h6
  refine ⟨⟨σ, h3, h4⟩, ?_⟩
  have := l₂.sub l₁
  rw [sub_zero] at this
  exact this.congr fun z => by ring

theorem bank_symm (h : SameBank E₁ E₂ V) : SameBank E₂ E₁ V := fun v hv => by
  obtain ⟨⟨σ, h1, h2⟩, h3⟩ := h v hv
  refine ⟨⟨σ, h2, h1⟩, ?_⟩
  have := h3.neg
  rw [neg_zero] at this
  exact this.congr fun z => by ring

end MoT.Num.N24_8
