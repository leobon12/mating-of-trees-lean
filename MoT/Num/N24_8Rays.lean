import IGBlueprint.Lib.N28_4FinIso
import IGBlueprint.Lib.N43_1FinPull
import IGBlueprint.Lib.N43_4FinPrC
import IGBlueprint.Lib.N43_3FinExcLim
import IGBlueprint.Lib.N65_4FinT2

/-!
# 24.8: two rays read in two half-planes

`iso_trk`: two paths with the same curve are the same up to the clock. `link_ae`: a ray of the second half-plane is mapped by a chart `F` to a ray of the first one, as long as it
stays in the chart, if the two fields correspond under `F` in the window of the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N43_2Fin (Xr Lv frozen28_3)
open IGBlueprint.Lib.N28_4Fin (Germ iso_of_ofRaw germ_of_iso)
open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N64_3Fin (Good late_code)
open IGBlueprint.Lib.N43_4Fin (ae_reads)

namespace MoT.Num.N24_8

local notation "I" => unitInterval

/-- The raw curve of a path which does not stop. -/
theorem raw_moves {x : ℝ → ℂ} {v : ℂ} {T : ℝ} (hx : Trk x v T) (ha : ∀ s < T, LocArc x s) (a b : I) (hab : a < b) : ∃ u ∈ Icc a b, hx.raw u ≠ hx.raw a := by
  have hab' : (a : ℝ) < b := hab
  have ha0 := a.2.1
  have hval : ∀ u : I, 0 < (u : ℝ) → hx.raw u = pt (x (T + Real.log u)) := fun u hu => by
    show pt (N30_1PrefixParts.prefixParam x v T u) = _
    unfold N30_1PrefixParts.prefixParam
    rw [ite_eq_right (not_le.2 hu)]
  let c : I := ⟨((a : ℝ) + b) / 2, by linarith [b.2.1], by linarith [a.2.2, b.2.2]⟩
  have hc0 : 0 < (c : ℝ) := by show 0 < ((a : ℝ) + b) / 2; linarith
  have hac : a ≤ c := by show (a : ℝ) ≤ ((a : ℝ) + b) / 2; linarith
  have hcb : (c : ℝ) < b := by show ((a : ℝ) + b) / 2 < b; linarith
  by_cases hca : hx.raw c = hx.raw a
  · have hb1 : (b : ℝ) ≤ 1 := b.2.2
    have hlog : Real.log c < Real.log b := Real.log_lt_log hc0 hcb
    have hlogb : Real.log b ≤ 0 := Real.log_nonpos b.2.1 hb1
    obtain ⟨q, hq, hne⟩ := N28_4Fin.LocArc.moves (ha (T + Real.log c) (by linarith)) (t := T + Real.log b) (by linarith)
    have h1 : (c : ℝ) ≤ Real.exp (q - T) := by
      rw [← Real.exp_log hc0]; exact Real.exp_le_exp.2 (by linarith [hq.1])
    have h2 : Real.exp (q - T) ≤ b := by
      rw [← Real.exp_log (hc0.trans hcb)]; exact Real.exp_le_exp.2 (by linarith [hq.2])
    refine ⟨⟨Real.exp (q - T), (Real.exp_pos _).le, h2.trans hb1⟩, ⟨hac.trans h1, h2⟩, fun hh => hne ?_⟩
    rw [← hca, hval _ (Real.exp_pos _), hval c hc0] at hh
    have h3 := OnePoint.coe_injective hh
    simpa using h3
  · exact ⟨c, ⟨hac, hcb.le⟩, hca⟩

/-- **Two paths with the same curve** are the same up to the clock. -/
theorem iso_trk {x y : ℝ → ℂ} {v v' : ℂ} {T T' : ℝ} (hx : Trk x v T) (hy : Trk y v' T') (ha : ∀ s < T, LocArc x s) (ha' : ∀ s < T', LocArc y s)
    (h : hx.crv = hy.crv) : ∀ s < T, ∃ s' < T', Germ x y s s' := by
  have m1 := raw_moves hx ha
  have m2 := raw_moves hy ha'
  obtain ⟨G, hG⟩ := iso_of_ofRaw m1 m2 h
  let U : ∀ T : ℝ, Iic T → I := fun T r => ⟨Real.exp (r - T), (Real.exp_pos _).le,
    Real.exp_le_one_iff.2 (by linarith [r.2.out])⟩
  have hU0 : ∀ (T : ℝ) (r : Iic T), 0 < ((U T r : I) : ℝ) := fun T r => Real.exp_pos _
  have hGpos : ∀ a : I, 0 < (a : ℝ) → 0 < ((G a : I) : ℝ) := fun a h3 => by
    have h4 : G 0 < G a := G.strictMono (show (0 : ℝ) < a from h3)
    rw [N1_2.orderIso_zero] at h4
    exact h4
  let f : Iic T → Iic T' := fun r => ⟨T' + Real.log (G (U T r) : I), by
    have := Real.log_nonpos (G (U T r)).2.1 (G (U T r)).2.2
    exact mem_Iic.2 (by linarith)⟩
  have hUf : ∀ r, U T' (f r) = G (U T r) := fun r => Subtype.ext (by
    show Real.exp (T' + Real.log (G (U T r) : I) - T') = _
    rw [add_sub_cancel_left, Real.exp_log (hGpos _ (hU0 T r))])
  have hf : StrictMono f := fun a b hab => by
    show T' + Real.log (G (U T a) : I) < T' + Real.log (G (U T b) : I)
    have h3 : U T a < U T b := Real.exp_lt_exp.2 (by
      have : (a : ℝ) < b := hab
      linarith)
    have := Real.log_lt_log (hGpos _ (hU0 T a)) (show ((G (U T a) : I) : ℝ) < _ from G.strictMono h3)
    linarith
  have hfs : Function.Surjective f := fun b => by
    obtain ⟨c, hc⟩ := G.surjective (U T' b)
    have hc0 : 0 < (c : ℝ) := by
      rcases (show (0 : ℝ) ≤ c from c.2.1).lt_or_eq with h3 | h3
      · exact h3
      · have : c = 0 := Subtype.ext h3.symm
        rw [this, N1_2.orderIso_zero] at hc
        have := hU0 T' b
        rw [← hc] at this
        exact absurd this (lt_irrefl _)
    refine ⟨⟨T + Real.log c, mem_Iic.2 (by
      have := Real.log_nonpos c.2.1 c.2.2
      linarith)⟩, Subtype.ext ?_⟩
    have h3 : U T ⟨T + Real.log c, mem_Iic.2 (by
      have := Real.log_nonpos c.2.1 c.2.2
      linarith)⟩ = c := Subtype.ext (by
        show Real.exp (T + Real.log c - T) = c
        rw [add_sub_cancel_left, Real.exp_log hc0])
    show T' + Real.log (G (U T _) : I) = b
    rw [h3, hc]
    show T' + Real.log (Real.exp ((b : ℝ) - T')) = b
    rw [Real.log_exp]; ring
  have hval : ∀ {x : ℝ → ℂ} {v : ℂ} {T : ℝ} (hx : Trk x v T) (r : Iic T), hx.raw (U T r) = pt (x r) := by
    intro x v T hx r
    show pt (N30_1PrefixParts.prefixParam x v T (Real.exp (r - T))) = _
    unfold N30_1PrefixParts.prefixParam
    rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel]
  let g : Iic T ≃o Iic T' := StrictMono.orderIsoOfSurjective f hf hfs
  have hg : ∀ r, y (g r) = x r := fun r => by
    have h3 := hG (U T r)
    rw [← hUf, hval hy, hval hx] at h3
    exact OnePoint.coe_injective h3
  intro s hs
  refine ⟨g ⟨s, hs.le⟩, lt_of_lt_of_le (show ((g ⟨s, hs.le⟩ : Iic T') : ℝ) < (g ⟨T, mem_Iic.2 le_rfl⟩ : Iic T') from g.strictMono hs) (g ⟨T, mem_Iic.2 le_rfl⟩).2,
    germ_of_iso g hg ⟨s, hs.le⟩ hs⟩

/-- **The image of a path** under a continuous map. -/
theorem crv_map {x : ℝ → ℂ} {v : ℂ} {T : ℝ} (hx : Trk x v T) {F : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hF : ContinuousOn F D) (hin : insert v (x '' Iic T) ⊆ D) :
    ∃ y : Trk (F ∘ x) (F v) T, y.crv = hx.crv.map (atInfinity F) := by
  have hy : Trk (F ∘ x) (F v) T := ⟨hF.comp hx.cont fun r hr => hin (Or.inr ⟨r, hr, rfl⟩),
    ((hF.continuousAt (hD.mem_nhds (hin (Or.inl rfl)))).tendsto).comp hx.bot⟩
  refine ⟨hy, ?_⟩
  have hK : IsCompact (pt '' insert v (x '' Iic T)) := (N43_4Fin.trk_compact hx).1.image OnePoint.continuous_coe
  have hr : ∀ u, hx.raw u ∈ pt '' insert v (x '' Iic T) := fun u => by
    rw [← hx.trace_crv, Trk.crv, N19_2.trace_ofRaw]; exact mem_range_self u
  have hc : ContinuousOn (atInfinity F) (pt '' insert v (x '' Iic T)) := (contOn_atInfinity hD hF).mono (image_mono hin)
  have e : hx.crv.map (atInfinity F) = _ := N17_2Chart.map_ofRaw (p := hx.raw) hK hr hc
  rw [e]
  refine congrArg Curve.ofRaw ?_
  ext u
  show pt (N30_1PrefixParts.prefixParam (F ∘ x) (F v) T u) = atInfinity F (pt (N30_1PrefixParts.prefixParam x v T u))
  unfold N30_1PrefixParts.prefixParam
  split_ifs <;> rfl

/-! ### The rays in a chart -/

variable {k θ : ℝ} {B : Steps} {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ}

/-- The field `h₂` of the second plane is the field `h₁` of the first plane in the chart `F` of the window `D`. -/
def Corr (k : ℝ) (D : Window) (F : ℂ → ℂ) (A : ℂ → ℝ) (h₂ h₁ : HField) : Prop :=
  ∀ O : Window, IsCompact (closure (points O)) → closure (points O) ⊆ points D → restrictField O h₂ = pullAdd O F (fun v => -chi k * A v) h₁

/-- **The ray from `z` in the second plane and the ray from `F z` in the first plane**: over each compact connected set of the chart they have the same image up to a common time. -/
def Link (k θ : ℝ) (B : Steps) (D V : Window) (F G : ℂ → ℂ) (z : ℂ) (h₂ h₁ : HField) : Prop :=
  ∀ B₁ : Steps, Good k θ B₁ (F z) h₁ → ∀ K : Set ℂ, IsCompact K → IsConnected K → K ⊆ points V → F z ∈ K →
    ∃ T ∈ Lv k θ B z h₂, ∃ T' ∈ Lv k θ B₁ (F z) h₁, ∃ (x : Trk (Xr k θ B z h₂) z T) (x' : Trk (Xr k θ B₁ (F z) h₁) (F z) T'),
      insert z (Xr k θ B z h₂ '' Iic T) ⊆ points D ∧ x.crv.map (atInfinity F) = x'.crv ∧ Xr k θ B₁ (F z) h₁ T' ∉ K ∧
        ∀ a, insert z (Xr k θ B z h₂ '' Iic a) ⊆ G '' K → a < T

theorem link_ae (hk : flowing k) (hB : B.valid) (C : Conf D V F G A) (hD : D ≤ hWin) (hV : V ≤ hWin) (z : ℕ → ℂ) (hz : ∀ j, z j ∈ H) :
    ∀ᵐ h₂ ∂B.law, ∀ h₁, Corr k D F A h₂ h₁ → ∀ j, z j ∈ points D → Link k θ B D V F G (z j) h₂ h₁ := by
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hw := ratW_basis (points hWin)
  have hHm : Harmonic (points hWin) B.mean := (N25_6Fin.mean_spec hB).1
  have f1 := ae_chart hk (version_of frozen28_3 hk) C hHG hHt hHc hD hHm θ hw hV (q := fun j => F (z j)) (e := id)
  have f1' : ∀ᵐ g ∂B.law, _ := f1
  have f2 : ∀ᵐ g ∂B.law, ∀ j, z j ∈ points D → ∀ i, _ → _ := ae_all_iff.2 fun j => by
    by_cases hj : z j ∈ points D
    · filter_upwards [ae_reads (θ := θ) (v := z j) hk hB (hz j) (w := pullW G (ratW (points hWin)) (points V)) fun i => by
        have h1 := (C.pull_basis hw hV).pair i
        exact ⟨h1.c1, h1.c2, h1.ins, h1.cpt, h1.sub.trans hD⟩] with g h1 _ using h1
    · exact ae_of_all _ fun _ h => absurd h hj
  filter_upwards [f1', f2] with h₂ g1 g2 h₁ hcor j hj B₁ hG₁ K hK hKc hKV hFK
  have hch := g1 hWin h₁ hV hcor
  have hGF : G (F (z j)) = z j := C.inv.1 hj
  obtain ⟨l, l1, l2⟩ := hw.ex K (points V) hK hKc V.isOpen hKV hV
  have hvl : F (z j) ∈ points (ratW (points hWin) l).1 := l1 hFK
  obtain ⟨T', hT', -, hT3, x', e1⟩ := hG₁.1.2 l hvl
  have s1 : points (ratW (points hWin) l).1 ⊆ points V := (subset_closure.trans (hw.pair l).ins.2).trans (subset_closure.trans l2)
  have hpt : points (pullW G (ratW (points hWin)) (points V) ⟨l, l2⟩).1 = G '' points (ratW (points hWin) l).1 := C.homeo.symm.points_imW s1
  have hul : z j ∈ points (pullW G (ratW (points hWin)) (points V) ⟨l, l2⟩).1 := by rw [hpt]; exact ⟨_, hvl, hGF⟩
  obtain ⟨T, hT, -, hT4, x, e3⟩ := g2 j hj ⟨l, l2⟩ hul
  have e2 := hch.eq j ⟨l, l2⟩ hvl
  have e4 := hch.tr j ⟨l, l2⟩ hvl
  simp only [id] at e2 e4
  rw [hGF] at e2 e4
  have hP := (C.pull_basis hw hV).pair ⟨l, l2⟩
  refine ⟨T, hT, T', hT', x, x', ?_, ?_, fun h => hT3 (l1 h), fun a ha => late_code (ha.trans ?_) hT4⟩
  · rw [e3] at e4
    have e5 : pt '' insert (z j) (Xr k θ B (z j) h₂ '' Iic T) ⊆ pt '' closure (points (pullW G (ratW (points hWin)) (points V) ⟨l, l2⟩).2) := by
      have e6 : x.crv.trace = pt '' insert (z j) (Xr k θ B (z j) h₂ '' Iic T) := x.trace_crv
      rw [← e6]; exact e4
    exact ((image_subset_image_iff OnePoint.coe_injective).1 e5).trans hP.sub
  · exact (congrArg (fun c : Curve => c.map (atInfinity F)) e3.symm).trans (e2.trans e1)
  · rw [hpt]; exact image_mono l1

end MoT.Num.N24_8
