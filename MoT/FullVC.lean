import MoT.S13R1G
import MoT.S12E2D
import MoT.Anc12Def

/-!
# Lemma 12.2, part 3: the hypotheses do not depend on the dilation

`weldable_dilate`: `Weldable` is invariant under `z ↦ a z`. `locRemHomeo_dilate`: so is `LocRemHomeo` of the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Full

open MoT.Anc MoT.S16RB MoT.S13R1

variable {γ a : ℝ}

/-! ## Images under a dilation -/

theorem map_mulR (ha : 0 < a) (μ : Measure ℝ) (S : Set ℝ) : (μ.map fun v => a⁻¹ * v) S = μ ((fun v => a⁻¹ * v) ⁻¹' S) :=
  (measurableEmbedding_mulLeft₀ (inv_pos.2 ha).ne').map_apply μ S

theorem map_mulC (ha : 0 < a) (μ : Measure ℂ) (S : Set ℂ) : (μ.map fun z => (a : ℂ)⁻¹ * z) S = μ ((fun z => (a : ℂ)⁻¹ * z) ⁻¹' S) :=
  (measurableEmbedding_mulLeft₀ (inv_ne ha)).map_apply μ S

theorem mem_mul {b : ℂ} (hb : b ≠ 0) {S : Set Sph} {x : Sph} : mul b x ∈ mul b '' S ↔ x ∈ S := (mul_inj hb).mem_set_image

theorem raySet_pre (ha : 0 < a) (s : Side) (B : Set ℝ) : (fun v => a⁻¹ * v) ⁻¹' raySet s B = raySet s ((fun v => a * v) '' B) := by
  ext v
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨a * x, ⟨x, hx, rfl⟩, ?_⟩
    have e : s.sign * x = a⁻¹ * v := e
    show s.sign * (a * x) = v
    rw [mul_left_comm, e, mul_inv_cancel_left₀ ha.ne']
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    show s.sign * x = a⁻¹ * (s.sign * (a * x))
    rw [mul_left_comm s.sign a x, inv_mul_cancel_left₀ ha.ne']

theorem bankImage_pre (ha : 0 < a) (F : SphereMap) (t : Side) (B : Set ℝ) (z : ℂ) :
    (a : ℂ)⁻¹ * z ∈ bankImage (mul (a : ℂ)⁻¹ ∘ F) t B ↔ z ∈ bankImage F t B := by
  show mul (a : ℂ)⁻¹ (pt z) ∈ (mul (a : ℂ)⁻¹ ∘ F) '' _ ↔ pt z ∈ F '' _
  rw [image_comp, mem_mul (inv_ne ha)]

/-- A piece of the dilated configuration is a dilated piece. -/
theorem piece_back (ha : 0 < a) (s : Side) {c : Curve} {p : Piece}
    (hp : IsPiece half (walls (sideOf s) fun _ => c.map (mul (a : ℂ)⁻¹)) p) :
    ∃ q, IsPiece half (walls (sideOf s) fun _ => c) q ∧ p.F = mul (a : ℂ)⁻¹ ∘ q.F := by
  have hc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have e : ((a⁻¹ : ℝ) : ℂ)⁻¹ = a := by rw [Complex.ofReal_inv, inv_inv]
  have hback : (c.map (mul (a : ℂ)⁻¹)).map (mul (a : ℂ)) = c := by
    rw [Lib.N73_1Fin.map_map_univ _ (continuous_mulSph (inv_ne ha)) (continuous_mulSph hc), mulSph_comp, mul_inv_cancel₀ hc, mulSph_one]
    exact Lib.N1_1.map_id _
  refine ⟨_, isPiece_move (inv_pos.2 ha) (A' := walls (sideOf s) fun _ => c) (fun t => ?_) hp, ?_⟩
  · have h := walls_map (inv_pos.2 ha) (sideOf s) (fun _ : Fin 1 => c.map (mul (a : ℂ)⁻¹)) t
    rw [← h, e, hback]
  · funext x
    show p.F x = mul (a : ℂ)⁻¹ (mul ((a⁻¹ : ℝ) : ℂ)⁻¹ (p.F x))
    rw [e, mul_inv_left hc]

theorem piece_sub {A : Side → Curve} {p : Piece} (hp : IsPiece half A p) : p.U ⊆ half := by
  obtain ⟨z, -, e⟩ := hp.1
  rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

/-- The field of a piece is the same in both charts. -/
theorem piece_chg (ha : 0 < a) {A : Side → Curve} {q : Piece} (hq : IsPiece half A q) (h : HField) :
    chg γ hWin (localCoord (mul (a : ℂ)⁻¹ ∘ q.F)) (chg γ hWin (mulChart a) h) = chg γ hWin (localCoord q.F) h := by
  refine chg_mul γ (Complex.ofReal_ne_zero.2 ha.ne') (conf_mul_half ha) (hq.2 .left).1.1 ?_ h
  have h1 := image_mono (f := mul (a : ℂ)⁻¹) (piece_sub hq)
  rw [S13R1.half_inv ha] at h1
  exact h1

/-! ## The invariance -/

/-- **A dilated configuration is a configuration** of Lemma 12.2, for the same rule. -/
theorem weldable_dilate {R : Measure ℂ → HField} {x : Weld} (hx : Weldable γ R x) (ha : 0 < a) : Weldable γ R (x.dilate γ a) := by
  have hc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hi := inv_ne ha
  obtain ⟨τ, M⟩ := exists_time hi x.c
  have hC := conf_mul_half ha
  have ecur : (x.dilate γ a).c = x.c.map (mul (a : ℂ)⁻¹) := rfl
  have hsymm : ∀ u, x.c.run (τ.symm u) = mul (a : ℂ) ((x.dilate γ a).c.run u) := fun u => by
    have := M.symm.run u; rwa [inv_inv] at this
  have hIcc : ∀ {u}, u ∈ Icc (0 : ℝ) 1 → τ.symm u ∈ Icc (0 : ℝ) 1 := fun hu => M.symm.mem_Icc.2 hu
  have hfin : ∀ z : ℂ, z ∈ (x.dilate γ a).c.finiteTrace ↔ (a : ℂ) * z ∈ x.c.finiteTrace := fun z => by
    show pt z ∈ (x.c.map _).trace ↔ pt _ ∈ x.c.trace
    rw [M.trace, show pt z = mul (a : ℂ)⁻¹ (pt ((a : ℂ) * z)) by rw [mul_pt, inv_mul_cancel_left₀ hc], mem_mul hi]
  have hseam : ∀ S : Set ℂ, (x.dilate γ a).seam S = x.seam ((fun z => (a : ℂ)⁻¹ * z) ⁻¹' S) := map_mulC ha x.seam
  have hray : ∀ S : Set ℝ, (x.dilate γ a).ray S = x.ray ((fun v => a⁻¹ * v) ⁻¹' S) := map_mulR ha x.ray
  have harc : ∀ I : Set ℝ, (fun z => (a : ℂ)⁻¹ * z) ⁻¹' (pt ⁻¹' ((x.dilate γ a).c.run '' (τ '' I))) = pt ⁻¹' (x.c.run '' I) := fun I => by
    ext z
    show mul (a : ℂ)⁻¹ (pt z) ∈ (x.dilate γ a).c.run '' (τ '' I) ↔ pt z ∈ x.c.run '' I
    rw [ecur, image_image]
    simp only [M.run]
    rw [← image_image (mul (a : ℂ)⁻¹) x.c.run, mem_mul hi]
  have hIoo : ∀ t u, τ '' Ioo (τ.symm t) (τ.symm u) = Ioo t u := fun t u => by
    rw [τ.image_Ioo, τ.apply_symm_apply, τ.apply_symm_apply]
  exact
  { simple := fun t ht u hu e => by
      have := hx.simple (hIcc ht) (hIcc hu) (by rw [hsymm, hsymm, e])
      exact τ.symm.injective this
    chord := by
      obtain ⟨h1, h2, h3⟩ := hx.chord
      refine ⟨?_, ?_, ?_⟩
      · show (x.c.map _).run 0 = _
        have := M.run 0
        rw [M.zero] at this
        rw [this, show x.c.run 0 = pt 0 from h1, S16RB.mul_zero']
      · show (x.c.map _).run 1 = _
        have := M.run 1
        rw [M.one] at this
        rw [this, show x.c.run 1 = pole from h2, mul_pole]
      · show (x.c.map _).trace ⊆ _
        rw [M.trace]
        refine (image_mono h3).trans ((image_closure_subset_closure_image (continuous_mulSph hi)).trans ?_)
        exact (congrArg closure (S13R1.half_inv ha)).subset
    order := fun s p hp q hq t ht u hu e1 e2 => by
      have k : ∀ v, |a * v| = a * |v| := fun v => by rw [abs_mul, abs_of_pos ha]
      have m : ∀ v ∈ s.ray, a * v ∈ s.ray := fun v hv => by
        show 0 < s.sign * (a * v)
        rw [mul_left_comm]; exact mul_pos ha hv
      have := hx.order s (a * p) (m p hp) (a * q) (m q hq) _ (hIcc ht) _ (hIcc hu) (by rw [hsymm, e1, mul_real]) (by rw [hsymm, e2, mul_real])
      rw [τ.symm.lt_iff_lt, k, k, mul_lt_mul_iff_right₀ ha] at this
      exact this
    pieces := fun U hU => by
      have h1 := isComp_mul hc hU
      rw [mul_sdiff hc, half_mul ha, ecur, M.trace, image_image] at h1
      simp only [mul_inv_right hc, image_id'] at h1
      obtain ⟨s, p, hp, e⟩ := hx.pieces _ h1
      refine ⟨s, _, isPiece_move ha (fun t => walls_map ha (sideOf s) (fun _ : Fin 1 => x.c) t) hp, ?_⟩
      show mul (a : ℂ)⁻¹ '' p.U = U
      rw [e, image_image]
      simp only [mul_inv_left hc, image_id']
    area := fun V ψ hψ B hB hm => by
      have h2 : ContinuousOn ψ B := hψ.diff.continuousOn.mono hB
      have hm' : MeasurableSet (ψ '' B) := hm.image_of_continuousOn_injOn h2 (hψ.inj.mono hB)
      have h3 : Conf (mulChart (a : ℂ) ∘ ψ) V hWin :=
        ⟨hC.diff.comp hψ.diff hψ.maps, hC.inj.comp hψ.inj hψ.maps, hC.maps.comp hψ.maps⟩
      show qArea γ (chg γ V ψ (chg γ hWin (mulChart a) x.h)) B = qArea γ (chg γ hWin (mulChart a) x.h) (ψ '' B)
      rw [chg_comp γ hC hψ, hx.area V _ h3 B hB hm, hx.area hWin _ hC _ (hψ.maps.mono_left hB).image_subset hm', image_comp]
    recover := fun b hb => by
      show R (qArea γ (chg γ hWin (mulChart b) (chg γ hWin (mulChart a) x.h))) = _
      have e : chg γ hWin (mulChart (b : ℂ)) (chg γ hWin (mulChart (a : ℂ)) x.h) = chg γ hWin (mulChart ((a * b : ℝ) : ℂ)) x.h := by
        rw [chg_comp γ hC (conf_mul_half hb)]
        congr 1; funext z
        show (a : ℂ) * ((b : ℂ) * z) = ((a * b : ℝ) : ℂ) * z
        rw [Complex.ofReal_mul, mul_assoc]
      show R _ = chg γ hWin (mulChart b) (chg γ hWin (mulChart a) x.h)
      rw [e]; exact hx.recover _ (mul_pos ha hb)
    null := by
      have hcl : MeasurableSet (x.dilate γ a).c.finiteTrace :=
        ((Lib.N19_2.isCompact_trace _).isClosed.preimage OnePoint.continuous_coe).measurableSet
      have hH : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
      refine measure_mono_null (t := (points hWin)ᶜ ∪ (points hWin ∩ (x.dilate γ a).c.finiteTrace)) (fun z hz => ?_)
        (measure_union_null (S12E2.area_compl γ _) ?_)
      · by_cases h : z ∈ points hWin
        exacts [Or.inr ⟨h, hz⟩, Or.inl h]
      · show qArea γ (chg γ hWin (mulChart a) x.h) _ = 0
        rw [hx.area hWin _ hC _ inter_subset_left (hH.inter hcl)]
        refine measure_mono_null ?_ hx.null
        rintro _ ⟨z, hz, rfl⟩
        exact (hfin z).1 hz.2
    seam_on := by
      rw [hseam]
      refine (congrArg x.seam ?_).trans hx.seam_on
      have := harc (Ioo 0 1)
      rw [show τ '' Ioo 0 1 = Ioo 0 1 by rw [τ.image_Ioo, M.zero, M.one]] at this
      rw [preimage_compl]
      exact congrArg compl this
    seam_atom := fun z => by
      rw [hseam]
      refine measure_mono_null (fun w hw => ?_) (hx.seam_atom (a * z))
      show w = a * z
      rw [← show (a : ℂ)⁻¹ * w = z from hw, mul_inv_cancel_left₀ hc]
    seam_pos := fun t u ht htu hu => by
      rw [hseam, ← hIoo, harc]
      exact hx.seam_pos _ _ (M.symm.zero ▸ τ.symm.monotone ht) (τ.symm.strictMono htu) (M.symm.one ▸ τ.symm.monotone hu)
    seam_fin := fun u hu => by
      rw [hseam, ← hIoo, harc, M.symm.zero]
      exact hx.seam_fin _ (M.symm.one ▸ τ.symm.strictMono hu)
    ray_zero := by
      rw [hray]
      refine measure_mono_null (fun v hv => ?_) hx.ray_zero
      have : a⁻¹ * v = 0 := hv
      exact (mul_eq_zero.1 this).resolve_left (inv_pos.2 ha).ne'
    ray_diffuse := by
      refine ⟨fun v => ?_, fun B hB ho hn => ?_⟩
      · rw [hray]
        refine measure_mono_null (fun w hw => ?_) (hx.ray_diffuse.1 (a * v))
        show w = a * v
        rw [← show a⁻¹ * w = v from hw, mul_inv_cancel_left₀ ha.ne']
      · rw [hray]
        refine hx.ray_diffuse.2 _ (fun v hv h0 => hB hv ?_) (ho.preimage (continuous_const_mul _)) ?_
        · show a⁻¹ * v = 0
          rw [show v = 0 from h0, mul_zero]
        · obtain ⟨v, hv⟩ := hn
          exact ⟨a * v, by show a⁻¹ * (a * v) ∈ B; rwa [inv_mul_cancel_left₀ ha.ne']⟩
    ray_fin := fun s b => by
      rw [hray, raySet_pre ha, image_mul_left_Ioc ha, mul_zero]
      exact hx.ray_fin s _
    total := by
      simp only [hseam, hray, preimage_univ, raySet_pre ha, image_mul_left_Ioi ha, mul_zero]
      exact hx.total
    contact_ray := by
      rw [hray]
      refine measure_mono_null (fun v hv => ?_) hx.contact_ray
      have h1 := (hfin ((a⁻¹ * v : ℝ) : ℂ)).1 hv
      rwa [← Complex.ofReal_mul, mul_inv_cancel_left₀ ha.ne'] at h1
    contact_seam := by
      rw [hseam]
      refine measure_mono_null (fun z hz => ?_) hx.contact_seam
      have h1 : ((a : ℂ)⁻¹ * z).im = 0 := hz
      rw [← Complex.ofReal_inv, Complex.im_ofReal_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (inv_pos.2 ha).ne'
    outer := fun s p hp B hB hm => by
      obtain ⟨q, hq, e⟩ := piece_back ha s hp
      show bankLen γ (chg γ hWin (localCoord p.F) (chg γ hWin (mulChart a) x.h)) s B = _
      rw [hray, e, piece_chg ha hq, hx.outer s q hq B hB hm]
      congr 1; ext v
      show (v : ℂ) ∈ bankImage q.F s B ↔ ((a⁻¹ * v : ℝ) : ℂ) ∈ bankImage (mul (a : ℂ)⁻¹ ∘ q.F) s B
      rw [Complex.ofReal_mul, Complex.ofReal_inv, bankImage_pre ha]
    inner := fun s p hp B hB hm => by
      obtain ⟨q, hq, e⟩ := piece_back ha s hp
      show bankLen γ (chg γ hWin (localCoord p.F) (chg γ hWin (mulChart a) x.h)) s.opp B = _
      rw [hseam, e, piece_chg ha hq, hx.inner s q hq B hB hm]
      congr 1; ext z
      exact (bankImage_pre ha q.F s.opp B z).symm }

/-- A finite point of the dilated curve is a finite point of the curve. -/
theorem mem_finiteTrace (ha : 0 < a) (x : Weld) (z : ℂ) : z ∈ (x.dilate γ a).c.finiteTrace ↔ (a : ℂ) * z ∈ x.c.finiteTrace := by
  have hc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  obtain ⟨τ, M⟩ := exists_time (inv_ne ha) x.c
  show pt z ∈ (x.c.map _).trace ↔ pt _ ∈ x.c.trace
  rw [M.trace, show pt z = mul (a : ℂ)⁻¹ (pt ((a : ℂ) * z)) by rw [mul_pt, inv_mul_cancel_left₀ hc], mem_mul (inv_ne ha)]

/-- **Local removability of the chord** does not depend on the dilation. -/
theorem locRemHomeo_dilate {x : Weld} (hx : LocRemHomeo IGBlueprint.H x.c.finiteTrace) (ha : 0 < a) :
    LocRemHomeo IGBlueprint.H (x.dilate γ a).c.finiteTrace := by
  intro U hU ho S hS hi hd
  have hc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  let g : ℂ → ℂ := fun w => (a : ℂ)⁻¹ * w
  have hg : Differentiable ℂ g := differentiable_id.const_mul _
  have hin : Function.Injective g := mul_right_injective₀ (inv_ne ha)
  have h1 : DifferentiableOn ℂ (S ∘ g) (g ⁻¹' U) := by
    refine hx (g ⁻¹' U) (fun w hw => ?_) (ho.preimage hg.continuous) (S ∘ g) (hS.comp hg.continuous.continuousOn fun _ h => h)
      (hi.comp hin.injOn fun _ h => h) (hd.comp hg.differentiableOn fun w hw => ⟨hw.1, fun h => hw.2 ?_⟩)
    · have h2 : 0 < ((a : ℂ)⁻¹ * w).im := hU hw
      rw [← Complex.ofReal_inv, Complex.im_ofReal_mul] at h2
      exact (mul_pos_iff_of_pos_left (inv_pos.2 ha)).1 h2
    · have := (mem_finiteTrace ha x _).1 h
      rwa [show (a : ℂ) * g w = w from mul_inv_cancel_left₀ hc w] at this
  have e : ∀ z : ℂ, g ((a : ℂ) * z) = z := fun z => inv_mul_cancel_left₀ hc z
  refine (h1.comp (differentiable_id.const_mul (a : ℂ)).differentiableOn fun z hz => ?_).congr fun z _ => ?_
  · show g ((a : ℂ) * z) ∈ U
    rwa [e]
  · show S z = S (g ((a : ℂ) * z))
    rw [e]

end MoT.Full
