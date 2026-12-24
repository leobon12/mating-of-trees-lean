import MoT.S26TRAA

/-!
# 26.Tr1, part B: the net length of two walks under a dilation

`Sim s e A A'`: the curve `A'` is `s A`, and `e` is the change of clock between the two normalized clocks (`Curve.run` has constant clock speed, which a
dilation changes). `Sim.common`: a common length of `A` goes to a common length of `A'` for the moved field. `netLen_dl`: the net length does not change.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TRA

open MoT.Sfc IGBlueprint.Lib

/-- The curve `A'` is `s A`, with the change of clock `e`. -/
structure Sim (s : ℝ) (e : ℝ ≃o ℝ) (A A' : Curve) : Prop where
  pos : 0 < s
  zero : e 0 = 0
  one : e 1 = 1
  run : ∀ t ∈ Icc (0 : ℝ) 1, A'.run (e t) = dl s (A.run t)

variable {s : ℝ} {e : ℝ ≃o ℝ} {A A' : Curve} {γ : ℝ}

theorem ne_of {s : ℝ} (hs : 0 < s) : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'

theorem Sim.mem (H : Sim s e A A') {t : ℝ} : e t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
  have h0 := e.le_iff_le (x := 0) (y := t)
  have h1 := e.le_iff_le (x := t) (y := 1)
  rw [H.zero] at h0; rw [H.one] at h1
  exact and_congr h0 h1

theorem Sim.memo (H : Sim s e A A') {t : ℝ} : e t ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (0 : ℝ) 1 := by
  have h0 := e.lt_iff_lt (x := 0) (y := t)
  have h1 := e.lt_iff_lt (x := t) (y := 1)
  rw [H.zero] at h0; rw [H.one] at h1
  exact and_congr h0 h1

theorem Sim.symm (H : Sim s e A A') : Sim s⁻¹ e.symm A' A where
  pos := inv_pos.2 H.pos
  zero := by rw [OrderIso.symm_apply_eq, H.zero]
  one := by rw [OrderIso.symm_apply_eq, H.one]
  run t ht := by
    have h1 : e.symm t ∈ Icc (0 : ℝ) 1 := H.mem.1 (by rwa [e.apply_symm_apply])
    have h2 := H.run _ h1
    rw [e.apply_symm_apply] at h2
    rw [h2]
    show _ = (dl ((s⁻¹ : ℝ) : ℂ) ∘ dl s) _
    rw [dl_dl, Complex.ofReal_inv, inv_mul_cancel₀ (ne_of H.pos), dl_one]; rfl

/-- A curve which is constant on no interval has such a change of clock to its image. -/
theorem exists_sim (hs : 0 < s) (hn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, A.run c ≠ A.run a) :
    ∃ e, Sim s e A (A.map (dl s)) := by
  have hc := dl_cont (ne_of hs)
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := dl s ∘ A.run) (hc.comp (N60_4Fin.run_cont A)).continuousOn
  have hm : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b h0 h1 h2 => by
    obtain ⟨c, h3, h4⟩ := hn a b h0 h1 h2
    exact ⟨c, h3, fun h5 => h4 ((dh (s : ℂ) (ne_of hs)).injective h5)⟩
  set f : ℝ → ℝ := fun t => if t ∈ Icc (0 : ℝ) 1 then φ t else t with hf
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, f t = φ t := fun t ht => ite_eq_left ht
  have hout : ∀ t ∉ Icc (0 : ℝ) 1, f t = t := fun t ht => ite_eq_right ht
  have hfm : StrictMono f := fun a b hab => by
    by_cases ha : a ∈ Icc (0 : ℝ) 1 <;> by_cases hb : b ∈ Icc (0 : ℝ) 1
    · rw [hin a ha, hin b hb]; exact hm ha hb hab
    · rw [hin a ha, hout b hb]
      exact (hφ.maps ha).2.trans_lt (not_le.1 fun h => hb ⟨ha.1.trans hab.le, h⟩)
    · rw [hout a ha, hin b hb]
      exact (not_le.1 fun h => ha ⟨h, hab.le.trans hb.2⟩).trans_le (hφ.maps hb).1
    · rwa [hout a ha, hout b hb]
  have hfs : Function.Surjective f := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨u, hu, rfl⟩ := hφ.surj ht
      exact ⟨u, hin u hu⟩
    · exact ⟨t, hout t ht⟩
  refine ⟨hfm.orderIsoOfSurjective f hfs, hs, ?_, ?_, fun t ht => ?_⟩
  · exact (hin 0 ⟨le_rfl, zero_le_one⟩).trans hφ.toClk.zero
  · exact (hin 1 ⟨zero_le_one, le_rfl⟩).trans hφ.toClk.one
  · show (Curve.ofFun (dl s ∘ A.run)).run (f t) = _
    rw [hin t ht, hφ.run t ht]; rfl

theorem Sim.trace (H : Sim s e A A') : A'.trace = dl s '' A.trace := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 : e.symm t ∈ Icc (0 : ℝ) 1 := H.mem.1 (by rwa [e.apply_symm_apply])
    exact ⟨_, ⟨_, h1, rfl⟩, by rw [← H.run _ h1, e.apply_symm_apply]⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨e t, H.mem.2 ht, H.run t ht⟩

/-! ### Charts -/

theorem coord_dl (s : ℂ) (F : SphereMap) : localCoord (dl s ∘ F) = fun z => s * localCoord F z := by
  funext z
  show value (dl s (F (pt z))) = s * value (F (pt z))
  cases F (pt z) using OnePoint.rec with
  | infty => exact (mul_zero s).symm
  | coe w => rfl

theorem dl_pole {s : ℂ} {x : Sph} : dl s x = pole ↔ x = pole := by
  cases x using OnePoint.rec with
  | infty => exact iff_of_true rfl rfl
  | coe w => exact iff_of_false (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _)

theorem extended_dl {s : ℂ} (hs : s ≠ 0) {F : SphereMap} {U V : Region} (h : Extended F U V) :
    Extended (dl s ∘ F) U (dl s '' V) := by
  obtain ⟨⟨hU, hV, hb, hc, hd⟩, hcl⟩ := h
  have hcont := dl_cont hs
  refine ⟨⟨hU, ⟨(dh s hs).isOpenMap V hV.1, hV.2.image _ hcont.continuousOn⟩,
    ((dh s hs).injective.injOn.bijOn_image).comp hb, hcont.comp_continuousOn hc, fun z hz hne => ?_⟩, hcont.comp_continuousOn hcl⟩
  rw [coord_dl]
  exact (hd z hz fun h => hne (dl_pole.2 h)).const_mul s

/-- The components of the complement go to the components of the complement. -/
theorem Sim.comps (H : Sim s e A A') {U : Set Sph} (hU : U ∈ componentsOf A.traceᶜ) : dl s '' U ∈ componentsOf A'.traceᶜ := by
  have h1 : IsComp (dl s '' A.traceᶜ) (dl s '' U) :=
    N30_1ExteriorNormalization.isComp_image_equiv (e := (dh (s : ℂ) (ne_of H.pos)).toEquiv) hU
      (dh (s : ℂ) (ne_of H.pos)).continuous.continuousOn (dh (s : ℂ) (ne_of H.pos)).symm.continuous.continuousOn
  have h2 : dl s '' A.traceᶜ = A'.traceᶜ := by
    rw [H.trace]; exact image_compl_eq (dh (s : ℂ) (ne_of H.pos)).bijective
  rw [h2] at h1
  exact h1

/-- The shore charts of `A` give shore charts of `A'`. -/
theorem Sim.chart (H : Sim s e A A') {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (h : ShoreChart A i F J u) :
    ShoreChart A' i (dl s ∘ F) J (e ∘ u) where
  comp := by
    obtain ⟨U, hU, hF⟩ := h.comp
    exact ⟨_, H.comps hU, extended_dl (ne_of H.pos) hF⟩
  isOpen := h.isOpen
  conn := h.conn
  cont := e.continuous.comp_continuousOn h.cont
  mono := by
    have hm := h.mono
    cases i
    · have hm : StrictMonoOn u J := by simpa [Side.select] using hm
      have : StrictMonoOn (e ∘ u) J := e.strictMono.comp_strictMonoOn hm
      simpa [Side.select] using this
    · have hm : StrictAntiOn u J := by simpa [Side.select] using hm
      have : StrictAntiOn (e ∘ u) J := e.strictMono.comp_strictAntiOn hm
      simpa [Side.select] using this
  maps x hx := H.memo.2 (h.maps hx)
  value x hx := by
    have h1 := h.maps hx
    show dl s (F (realPt x)) = A'.run (e (u x))
    rw [H.run _ ⟨h1.1.le, h1.2.le⟩, h.value x hx]

theorem Sim.seen (H : Sim s e A A') {i : Side} {t : ℝ} (h : t ∈ Sfc.seen A i) : e t ∈ Sfc.seen A' i := by
  obtain ⟨F, J, u, h1, x, hx, rfl⟩ := h
  exact ⟨_, J, _, H.chart h1, x, hx, rfl⟩

/-- The field in a chart does not see the dilation, if the curve goes to `∞`. -/
theorem chg_dl (hs : 0 < s) (h : PlaneField) (hA : pole ∈ A.trace) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ}
    (hF : ShoreChart A i F J u) :
    chg γ hWin (localCoord (dl s ∘ F)) (chg γ ⊤ (fun z => (s : ℂ)⁻¹ * z) h) = chg γ hWin (localCoord F) h := by
  obtain ⟨U, hU, ⟨⟨-, -, hb, -, hd⟩, -⟩⟩ := hF.comp
  have hs0 := ne_of hs
  have hUp : pole ∉ U := by
    obtain ⟨z, hz, rfl⟩ := hU
    exact fun h => connectedComponentIn_subset _ _ h hA
  have hH : ∀ z ∈ points hWin, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have hfin : ∀ z ∈ points hWin, F (pt z) ≠ pole := fun z hz h => hUp (h ▸ hb.mapsTo (hH z hz))
  have hval : ∀ z ∈ points hWin, F (pt z) = pt (localCoord F z) := fun z hz => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hfin z hz)
    show _ = pt (value (F (pt z)))
    rw [← hw]; rfl
  have hc : Conf (localCoord F) hWin ⊤ := by
    refine ⟨fun z hz => (hd z (hH z hz) (hfin z hz)).differentiableWithinAt, fun z hz w hw hzw => ?_, fun _ _ => trivial⟩
    have h1 : F (pt z) = F (pt w) := by rw [hval z hz, hval w hw]; exact congrArg pt hzw
    exact OnePoint.coe_injective (hb.injOn (hH z hz) (hH w hw) h1)
  have hc' : Conf (fun z => (s : ℂ) * localCoord F z) hWin ⊤ :=
    ⟨hc.diff.const_mul _, fun z hz w hw h => hc.inj hz hw (mul_left_cancel₀ hs0 h), fun _ _ => trivial⟩
  rw [coord_dl]
  refine (chg_comp γ (conf_mul_plane (inv_ne_zero hs0)) hc' h).trans ?_
  congr 1
  funext z
  exact inv_mul_cancel_left₀ hs0 _

/-- **The length of a walk under a dilation.** -/
theorem Sim.common (H : Sim s e A A') (hA : pole ∈ A.trace) {h : PlaneField} {ν : Measure ℝ} (hν : IsCommonLength γ h A ν) :
    IsCommonLength γ (chg γ ⊤ (fun z => (s : ℂ)⁻¹ * z) h) A' (ν.map e) := by
  have hem : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  intro i
  refine ⟨?_, fun F J u hF => ?_⟩
  · rw [hem.map_apply]
    exact measure_mono_null (fun t ht h1 => ht (H.seen h1)) (hν i).1
  · have h1 := H.symm.chart hF
    have h2 := (hν i).2 _ _ _ h1
    have hu : e ∘ (e.symm ∘ u) = u := funext fun x => e.apply_symm_apply _
    have h3 : (e ⁻¹' (u '' J)) = (e.symm ∘ u) '' J := by
      ext t
      constructor
      · rintro ⟨x, hx, h⟩
        exact ⟨x, hx, by show e.symm (u x) = t; rw [h, e.symm_apply_apply]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (e.apply_symm_apply _).symm⟩
    have h4 : dl s ∘ (dl ((s⁻¹ : ℝ) : ℂ) ∘ F) = F := by
      rw [← Function.comp_assoc, dl_dl, Complex.ofReal_inv, mul_inv_cancel₀ (ne_of H.pos), dl_one]; rfl
    have h5 := chg_dl (γ := γ) H.pos h hA h1
    rw [h4] at h5
    rw [hem.restrict_map, h3, h2, h5]
    have h6 : AEMeasurable (e.symm ∘ u) ((qLenOn γ J (chg γ hWin (localCoord (dl ((s⁻¹ : ℝ) : ℂ) ∘ F)) h)).restrict J) :=
      (h1.cont).aemeasurable hF.isOpen.measurableSet
    rw [AEMeasurable.map_map_of_aemeasurable hem.measurable.aemeasurable h6, hu]

/-! ### Mergers -/

theorem Sim.part (H : Sim s e A A') {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : A'.part (e a) 1 = (A.part a 1).map (dl s) := by
  have hc := dl_cont (ne_of H.pos)
  rw [N60_4Fin.part_map ha.1.le ha.2.le le_rfl hc.continuousOn]
  have h1 := N47_2Fin.part_of (d := A') (G := dl s ∘ A.run) (σ := e) ha.2.le e.continuous.continuousOn
    (e.monotone.monotoneOn _) fun t ht => H.run t ⟨ha.1.le.trans ht.1, ht.2⟩
  rw [H.one] at h1
  exact h1

theorem tails {B B' : Curve} {f : ℝ ≃o ℝ} (H : Sim s e A A') (H' : Sim s f B B') (p : ℝ × ℝ) :
    (e p.1, f p.2) ∈ A'.tailPairs B' ↔ p ∈ A.tailPairs B := by
  show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  dsimp only
  rw [H.memo, H'.memo]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [H.part h1, H'.part h2]
  exact ⟨map_dl_inj (ne_of H.pos), fun h => by rw [h]⟩

theorem merger_dl {B B' : Curve} {f : ℝ ≃o ℝ} (H : Sim s e A A') (H' : Sim s f B B') (hm : IsLeast (A.tailPairs B) (A.merger B)) :
    A'.merger B' = (e (A.merger B).1, f (A.merger B).2) := by
  have h1 : IsLeast (A'.tailPairs B') (e (A.merger B).1, f (A.merger B).2) := by
    refine ⟨(tails H H' _).2 hm.1, fun q hq => ?_⟩
    have h2 : q = (e (e.symm q.1), f (f.symm q.2)) := by simp
    rw [h2] at hq ⊢
    have h3 := hm.2 ((tails H H' (e.symm q.1, f.symm q.2)).1 hq)
    exact ⟨e.monotone h3.1, f.monotone h3.2⟩
  exact (Classical.epsilon_spec ⟨_, h1⟩ : IsLeast (A'.tailPairs B') (A'.merger B')).unique h1

/-- **The net length of two walks does not change** under a dilation of field and walks. -/
theorem netLen_dl {B : Curve} (hs : 0 < s) (h : PlaneField) (hAp : pole ∈ A.trace) (hBp : pole ∈ B.trace)
    (hAn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, A.run c ≠ A.run a)
    (hBn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, B.run c ≠ B.run a)
    (hA : IsCommonLength γ h A (wallLen γ h A)) (hB : IsCommonLength γ h B (wallLen γ h B))
    (hm : IsLeast (A.tailPairs B) (A.merger B)) :
    netLen γ (chg γ ⊤ (fun z => (s : ℂ)⁻¹ * z) h) (A.map (dl s)) (B.map (dl s)) = netLen γ h A B := by
  obtain ⟨e, He⟩ := exists_sim hs hAn
  obtain ⟨f, Hf⟩ := exists_sim hs hBn
  unfold netLen
  by_cases hAB : A = B
  · rw [ite_eq_left hAB, ite_eq_left (by rw [hAB])]
  rw [ite_eq_right hAB, ite_eq_right fun h => hAB (map_dl_inj (ne_of hs) h), wallLen_eq (He.common hAp hA), wallLen_eq (Hf.common hBp hB),
    merger_dl He Hf hm]
  have key : ∀ {e : ℝ ≃o ℝ} {X : Curve}, Sim s e X (X.map (dl s)) → ∀ (ν : Measure ℝ) (x : ℝ), ν.map e (Icc 0 (e x)) = ν (Icc 0 x) := by
    intro e X H ν x
    have hem : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    rw [hem.map_apply]
    congr 1
    ext t
    have h0 := e.le_iff_le (x := 0) (y := t)
    rw [H.zero] at h0
    exact and_congr h0 e.le_iff_le
  dsimp only
  rw [key He, key Hf]

end MoT.S26TRA
