import MoT.S11JF
import MoT.Num.N11_5B

/-! # Statement 11.5 (text Lemma `l:join`): slit charts converge, boundary values included, both sides

The side `s` is the side of the curve. Its real ray `s.ray` is the negative one on the left and the positive one on the right
(the text: "the negative ray", and "the analogous assertion holds on the right"). The other ray, `-(s.sign * u)` with `u ≥ 0`,
goes to the curve. A boundary value of `F` at a real point `x` is `extendFrom H F x`, the limit from `H`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology QuantumZipper
open IGBlueprint (Side pt sdist)
open MoT.S11J (sideComp)
open scoped ENNReal

namespace MoT.Num

/-- The times `t ≥ 0` up to `a`. For `a = ⊤` this is `[0, ∞)`. -/
def upTo (a : ℝ≥0∞) : Set ℝ := {t | 0 ≤ t ∧ ENNReal.ofReal t ≤ a}

/-- A simple arc from `0`, otherwise in `ℍ`: stopped at the time `T < ∞` (at a point of `ℍ`) and then constant, or, for `T = ⊤`,
going to infinity. -/
structure ZipArc (η : ℝ → ℂ) (T : ℝ≥0∞) : Prop where
  pos : 0 < T
  zero : η 0 = 0
  cont : ContinuousOn η (Ici 0)
  inj : InjOn η (upTo T)
  mem : ∀ t, 0 < t → η t ∈ H
  stop : ∀ t, 0 ≤ t → T ≤ ENNReal.ofReal t → η t = η T.toReal
  proper : T = ⊤ → Tendsto (fun t => ‖η t‖) atTop atTop

/-- `D_n` of the text: the slit domain in the finite case, the component on the side `s` in the infinite case. -/
def zipDom (s : Side) (η : ℝ → ℂ) (T : ℝ≥0∞) : Set ℂ := if T = ⊤ then sideComp η s else H \ η '' Ici 0

/-- `F` maps `ℍ` conformally onto `zipDom s η T`, takes the ray of the side onto itself increasingly, fixes `0`, and takes the
points `-(s.sign * u)`, `0 ≤ u ≤ a`, in order along the curve, from `0` to its end. -/
structure ZipChart (s : Side) (η : ℝ → ℂ) (T a : ℝ≥0∞) (F : ℂ → ℂ) : Prop where
  arc : ZipArc η T
  top : a = ⊤ ↔ T = ⊤
  diff : DifferentiableOn ℂ F H
  bij : BijOn F H (zipDom s η T)
  zero : Tendsto F (𝓝[H] 0) (𝓝 0)
  ray : ∃ g : ℝ → ℝ, StrictMonoOn g s.ray ∧ g '' s.ray = s.ray ∧ ∀ x ∈ s.ray, Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (g x : ℂ))
  along : ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ StrictMonoOn τ (upTo a) ∧ τ '' upTo a = upTo T ∧
    ∀ u ∈ upTo a, Tendsto F (𝓝[H] ((-(s.sign * u) : ℝ) : ℂ)) (𝓝 (η (τ u)))

/-- The properties which determine the limit: conformal onto the component of `ℍ \ η` on the side `s`, `0` and `∞` fixed, and the
boundary values `g` on the ray of the side. -/
structure ZipLimit (s : Side) (η : ℝ → ℂ) (g : ℝ → ℝ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F H
  bij : BijOn F H (sideComp η s)
  zero : Tendsto F (𝓝[H] 0) (𝓝 0)
  infty : Tendsto F (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ)
  ray : ∀ x ∈ s.ray, Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (g x : ℂ))

/-! ## Proof: the left side, then reflection -/

open MoT.S11J QuantumZipper.CA QuantumZipper.CA.Uniformizer

theorem ray_left : Side.left.ray = Iio (0 : ℝ) := by
  ext x; simp [Side.ray, Side.sign]

theorem sideComp_left (η : ℝ → ℂ) : sideComp η .left = leftComponent η := by
  simp [sideComp, Side.select]

theorem sideComp_right (η : ℝ → ℂ) : sideComp η .right = rightComponent η := by
  simp [sideComp, Side.select]

theorem zipDom_subset_H_left (η : ℝ → ℂ) (T : ℝ≥0∞) : zipDom .left η T ⊆ H := by
  unfold zipDom; split
  · rw [sideComp_left]; exact leftComponent_subset_H η
  · exact sdiff_subset

theorem n11_5_left {η : ℝ → ℂ} (hη : IsSimpleChord η) {ηn : ℕ → ℝ → ℂ} {T a : ℕ → ℝ≥0∞} {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, ZipChart .left (ηn n) (T n) (a n) (F n))
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → sdist (pt (ηn n t)) (pt (η t)) < ε)
    (ha : Tendsto a atTop (𝓝 ⊤)) {g : ℝ → ℝ} (hg : StrictMonoOn g (Iio 0)) (hgi : g '' Iio 0 = Iio 0)
    (hlim : ∀ x : ℝ, x < 0 → Tendsto (fun n => extendFrom H (F n) (x : ℂ)) atTop (𝓝 (g x : ℂ))) :
    ∃ Φ : ℂ → ℂ, ZipLimit .left η g Φ ∧ ZipChart .left η ⊤ ⊤ Φ ∧ (∀ G', ZipLimit .left η g G' → EqOn G' Φ H) ∧
      TendstoLocallyUniformlyOn F Φ atTop H ∧
      ∀ R : ℝ, TendstoUniformlyOn (fun n (u : ℝ) => extendFrom H (F n) (u : ℂ))
        (fun u : ℝ => extendFrom H Φ (u : ℂ)) atTop (Icc 0 R) := by
  have hbar : ∀ n t, 0 ≤ t → ηn n t ∈ Hbar := fun n t ht => by
    rcases ht.lt_or_eq with h | h
    · exact H_subset_Hbar ((hF n).arc.mem t h)
    · rw [← h, (hF n).arc.zero]; exact Car.ofReal_mem_Hbar 0
  have hcl : ∀ x : ℝ, (x : ℂ) ∈ closure H := fun x => by
    rw [Car.closure_H_eq_Hbar]; exact Car.ofReal_mem_Hbar x
  have hD : ∀ n, zipDom .left (ηn n) (T n) = leftComponent (ηn n) ∨ zipDom .left (ηn n) (T n) = H \ ηn n '' Ici 0 := by
    intro n
    unfold zipDom; split
    · exact Or.inl (sideComp_left _)
    · exact Or.inr rfl
  have hr := fun n => (hF n).ray
  simp only [ray_left] at hr
  choose gn hgnm hgni hgnt using hr
  have hgn : ∀ n, ∀ x : ℝ, x < 0 → gn n x < 0 := fun n x hx => by
    have h : gn n x ∈ gn n '' Iio 0 := mem_image_of_mem _ hx
    rwa [hgni n] at h
  have hlim' : ∀ x : ℝ, x < 0 → Tendsto (fun n => gn n x) atTop (𝓝 (g x)) := fun x hx => by
    have e : (fun n => extendFrom H (F n) (x : ℂ)) = fun n => (gn n x : ℂ) :=
      funext fun n => extendFrom_eq (hcl x) (hgnt n x hx)
    have h := hlim x hx
    rw [e] at h
    exact tendsto_ofReal_iff.1 h
  have hg1 : g (-1) < 0 := by
    have h : g (-1) ∈ g '' Iio 0 := mem_image_of_mem _ (show (-1 : ℝ) < 0 by norm_num)
    rwa [hgi] at h
  set p : ℝ := -g (-1) with hpdef
  have hp : 0 < p := by rw [hpdef]; linarith
  have hgp : g (-1) = -p := by rw [hpdef, neg_neg]
  obtain ⟨Φ, hΦ⟩ := exists_ref hη hp
  have hd : ∀ n, DifferentiableOn ℂ (F n) H := fun n => (hF n).diff
  obtain ⟨hloc, hΦray⟩ := interior hη hbar hconv hd (fun n => (hF n).bij) hD hgnt hgn hg hgi hlim' hp hgp hΦ
  obtain ⟨Gh, hGF, hGc, -, -, -, -, v, hvc, hvm, hv0, hvt, hvη⟩ := corr_left hη hp hΦ
  -- the inverse of the time change of the boundary
  set U : ℝ → ℝ := fun t => if 0 ≤ t then v t else t with hU
  have hUp : ∀ t, 0 ≤ t → U t = v t := fun t ht => if_pos ht
  have hUn : ∀ t, t ≤ 0 → U t = t := fun t ht => by
    rcases ht.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · rw [h, hUp 0 le_rfl, hv0]
  have hvpos : ∀ t, 0 ≤ t → 0 ≤ v t := fun t ht => by
    rw [← hv0]; exact hvm.monotoneOn self_mem_Ici ht ht
  have hUm : StrictMono U := by
    refine StrictMonoOn.Iic_union_Ici (a := (0 : ℝ)) (fun x hx y hy hxy => ?_) (fun x hx y hy hxy => ?_)
    · rw [hUn x hx, hUn y hy]; exact hxy
    · rw [hUp x hx, hUp y hy]; exact hvm hx hy hxy
  have hUs : Function.Surjective U := fun y => by
    rcases le_total y 0 with hy | hy
    · exact ⟨y, hUn y hy⟩
    · obtain ⟨b, hb1, hb2⟩ := ((hvt.eventually_ge_atTop y).and (eventually_ge_atTop (0 : ℝ))).exists
      obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hb2 (hvc.mono Icc_subset_Ici_self)
        (show y ∈ Icc (v 0) (v b) by rw [hv0]; exact ⟨hy, hb1⟩)
      exact ⟨t, (hUp t ht.1).trans hty⟩
  set e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective U hUm hUs with he
  set σ0 : ℝ → ℝ := fun x => e.symm x with hσ
  have hUσ : ∀ x, U (σ0 x) = x := fun x => e.apply_symm_apply x
  have hσU : ∀ t, σ0 (U t) = t := fun t => e.symm_apply_apply t
  have hσc : Continuous σ0 := e.symm.continuous
  have hσm : StrictMono σ0 := e.symm.strictMono
  have hσ00 : σ0 0 = 0 := by
    have h := hσU 0
    rwa [hUn 0 le_rfl] at h
  have hσn : ∀ x, 0 ≤ x → 0 ≤ σ0 x := fun x hx => by rw [← hσ00]; exact hσm.monotone hx
  have hvσ : ∀ x, 0 ≤ x → v (σ0 x) = x := fun x hx => by rw [← hUp _ (hσn x hx), hUσ]
  have hΦσ : ∀ x : ℝ, 0 ≤ x → Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (η (σ0 x))) := fun x hx => by
    have h := Car.tendsto_nhdsWithin_H_of_extension hGF hGc (Car.ofReal_mem_Hbar x)
    have e2 : Gh (x : ℂ) = η (σ0 x) := by
      rw [← hvη _ (hσn x hx), hvσ x hx]
    rwa [e2] at h
  have hσimg : σ0 '' Ici 0 = Ici 0 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact hσn x hx
    · intro t ht
      exact ⟨v t, hvpos t ht, by rw [← hUp t ht, hσU]⟩
  -- the times of the approximating charts
  have hal := fun n => (hF n).along
  have hsgn : ∀ u : ℝ, -(Side.left.sign * u) = u := fun u => by simp [Side.sign]
  simp only [hsgn] at hal
  choose τ hτ0 hτm hτi hτt using hal
  have hτ : ∀ R : ℝ, ∀ᶠ n in atTop, MonotoneOn (τ n) (Icc 0 R) ∧
      ∀ u ∈ Icc 0 R, 0 ≤ τ n u ∧ Tendsto (F n) (𝓝[H] (u : ℂ)) (𝓝 (ηn n (τ n u))) := fun R => by
    refine (ha.eventually_const_lt (ENNReal.ofReal_lt_top (r := R))).mono fun n hn => ?_
    have hsub : Icc 0 R ⊆ upTo (a n) := fun u hu => ⟨hu.1, (ENNReal.ofReal_le_ofReal hu.2).trans hn.le⟩
    refine ⟨(hτm n).monotoneOn.mono hsub, fun u hu => ⟨?_, hτt n u (hsub hu)⟩⟩
    have h : τ n u ∈ τ n '' upTo (a n) := mem_image_of_mem _ (hsub hu)
    rw [hτi n] at h
    exact h.1
  have hH : ∀ n, MapsTo (F n) H H := fun n => (hF n).bij.mapsTo.mono_right (zipDom_subset_H_left _ _)
  have hΦH : MapsTo Φ H H := hΦ.bij.mapsTo.mono_right (leftComponent_subset_H η)
  have hunif := boundary_uniform hη hbar hconv hd hH hΦ.diff hΦH (fun z hz => hloc.tendsto_at hz) hτ0 hτ hσc hσ00 hσn hΦσ
  have hlimit : ZipLimit .left η g Φ :=
    { diff := hΦ.diff
      bij := by rw [sideComp_left]; exact hΦ.bij
      zero := hΦ.zero
      infty := hΦ.infty
      ray := fun x hx => by rw [ray_left] at hx; exact hΦray x hx }
  have hupTo : upTo ⊤ = Ici (0 : ℝ) := by
    ext t; simp [upTo]
  have hchart : ZipChart .left η ⊤ ⊤ Φ :=
    { arc :=
        { pos := ENNReal.zero_lt_top
          zero := hη.1
          cont := hη.2.1
          inj := by rw [hupTo]; exact hη.2.2.1
          mem := hη.2.2.2.1
          stop := fun t _ h => absurd (top_le_iff.1 h) ENNReal.ofReal_ne_top
          proper := fun _ => hη.2.2.2.2 }
      top := Iff.rfl
      diff := hΦ.diff
      bij := by rw [zipDom, if_pos rfl, sideComp_left]; exact hΦ.bij
      zero := hΦ.zero
      ray := by rw [ray_left]; exact ⟨g, hg, hgi, hΦray⟩
      along := by
        refine ⟨σ0, hσ00, hσm.strictMonoOn _, by rw [hupTo]; exact hσimg, fun u hu => ?_⟩
        rw [hupTo] at hu
        rw [hsgn]; exact hΦσ u hu }
  refine ⟨Φ, hlimit, hchart, fun G' hG' => ?_, hloc, fun R => ?_⟩
  · have hb := hG'.bij
    rw [sideComp_left] at hb
    exact uniq hη hp hΦ hG'.diff hb hg hgi hgp (fun x hx => hG'.ray x (by rw [ray_left]; exact hx))
  · refine (hunif R).congr ((hτ R).mono fun n hn u hu => ?_) |>.congr_right fun u hu => ?_
    · exact (extendFrom_eq (hcl u) (hn.2 u hu).2).symm
    · exact (extendFrom_eq (hcl u) (hΦσ u hu.1)).symm

/-! ### Reflection -/

theorem uniformContinuous_refl : UniformContinuous Uniformizer.refl := Complex.isometry_conj.uniformContinuous.neg

theorem sideComp_refl (η : ℝ → ℂ) (s : Side) : sideComp (Uniformizer.refl ∘ η) s.opp = Uniformizer.refl ⁻¹' sideComp η s := by
  cases s
  · have h := preimage_right (Uniformizer.refl ∘ η)
    have e : (Uniformizer.refl ∘ Uniformizer.refl ∘ η) = η := funext fun t => refl_refl _
    rw [e] at h
    show sideComp (Uniformizer.refl ∘ η) .right = Uniformizer.refl ⁻¹' sideComp η .left
    rw [sideComp_right, sideComp_left, ← h]
    ext z; simp
  · show sideComp (Uniformizer.refl ∘ η) .left = Uniformizer.refl ⁻¹' sideComp η .right
    rw [sideComp_left, sideComp_right, preimage_right]

theorem slit_refl (η : ℝ → ℂ) : Uniformizer.refl ⁻¹' (H \ η '' Ici 0) = H \ (Uniformizer.refl ∘ η) '' Ici 0 := by
  ext z
  rw [mem_preimage, Set.mem_sdiff, Set.mem_sdiff, refl_mem_H_iff, image_comp]
  refine and_congr Iff.rfl (not_congr ⟨fun h => ⟨_, h, refl_refl z⟩, ?_⟩)
  rintro ⟨w, hw, rfl⟩; rwa [refl_refl]

theorem zipDom_refl (s : Side) (η : ℝ → ℂ) (T : ℝ≥0∞) : zipDom s.opp (Uniformizer.refl ∘ η) T = Uniformizer.refl ⁻¹' zipDom s η T := by
  unfold zipDom; split
  · exact sideComp_refl η s
  · exact (slit_refl η).symm

theorem sign_opp (s : Side) : s.opp.sign = -s.sign := by
  cases s <;> simp [Side.opp, Side.sign]

theorem mem_ray_opp (s : Side) (x : ℝ) : x ∈ s.opp.ray ↔ -x ∈ s.ray := by
  show 0 < s.opp.sign * x ↔ 0 < s.sign * -x
  rw [sign_opp, neg_mul, mul_neg]

theorem ray_refl (s : Side) {g : ℝ → ℝ} (hg : StrictMonoOn g s.ray) (hgi : g '' s.ray = s.ray) :
    StrictMonoOn (fun x => -g (-x)) s.opp.ray ∧ (fun x => -g (-x)) '' s.opp.ray = s.opp.ray := by
  refine ⟨fun x hx y hy hxy => ?_, Subset.antisymm ?_ fun y hy => ?_⟩
  · exact neg_lt_neg (hg ((mem_ray_opp s y).1 hy) ((mem_ray_opp s x).1 hx) (neg_lt_neg hxy))
  · rintro _ ⟨x, hx, rfl⟩
    refine (mem_ray_opp s _).2 ?_
    rw [neg_neg, ← hgi]
    exact mem_image_of_mem _ ((mem_ray_opp s x).1 hx)
  · obtain ⟨x, hx, hxy⟩ := hgi.symm ▸ (mem_ray_opp s y).1 hy
    refine ⟨-x, (mem_ray_opp s _).2 (by rwa [neg_neg]), ?_⟩
    show -g (- -x) = y
    rw [neg_neg, hxy, neg_neg]

theorem tendsto_reflBdry {F : ℂ → ℂ} {x : ℝ} {w : ℂ} (h : Tendsto F (𝓝[H] ((-x : ℝ) : ℂ)) (𝓝 w)) :
    Tendsto (fun v => Uniformizer.refl (F (Uniformizer.refl v))) (𝓝[H] (x : ℂ)) (𝓝 (Uniformizer.refl w)) :=
  tendsto_reflMap (by rw [refl_real, refl_refl]; exact h)

theorem diff_refl {F : ℂ → ℂ} (h : DifferentiableOn ℂ F H) : DifferentiableOn ℂ (fun v => Uniformizer.refl (F (Uniformizer.refl v))) H :=
  fun z hz => (differentiableAt_refl_comp_refl
    (h.differentiableAt (isOpen_H.mem_nhds (refl_mem_H_iff.2 hz)))).differentiableWithinAt

theorem bij_refl {F : ℂ → ℂ} {D : Set ℂ} (h : BijOn F H D) : BijOn (fun v => Uniformizer.refl (F (Uniformizer.refl v))) H (Uniformizer.refl ⁻¹' D) := by
  have h1 : BijOn Uniformizer.refl D (Uniformizer.refl ⁻¹' D) :=
    ⟨fun z hz => by rw [mem_preimage, refl_refl]; exact hz, refl_injective.injOn, fun z hz => ⟨_, hz, refl_refl z⟩⟩
  exact h1.comp (h.comp bijOn_refl_H)

theorem tendsto_reflZero {F : ℂ → ℂ} (h : Tendsto F (𝓝[H] 0) (𝓝 0)) :
    Tendsto (fun v => Uniformizer.refl (F (Uniformizer.refl v))) (𝓝[H] 0) (𝓝 0) :=
  tendsto_reflMap (by rw [refl_zero]; exact h)

theorem zipArc_refl {η : ℝ → ℂ} {T : ℝ≥0∞} (h : ZipArc η T) : ZipArc (Uniformizer.refl ∘ η) T :=
  { pos := h.pos
    zero := by show Uniformizer.refl (η 0) = 0; rw [h.zero, refl_zero]
    cont := continuous_refl.comp_continuousOn h.cont
    inj := refl_injective.comp_injOn h.inj
    mem := fun t ht => refl_mem_H_iff.2 (h.mem t ht)
    stop := fun t ht hT => congrArg Uniformizer.refl (h.stop t ht hT)
    proper := fun hT => by simpa [Function.comp_def] using h.proper hT }

theorem zipChart_refl {s : Side} {η : ℝ → ℂ} {T a : ℝ≥0∞} {F : ℂ → ℂ} (h : ZipChart s η T a F) :
    ZipChart s.opp (Uniformizer.refl ∘ η) T a (fun v => Uniformizer.refl (F (Uniformizer.refl v))) :=
  { arc := zipArc_refl h.arc
    top := h.top
    diff := diff_refl h.diff
    bij := by rw [zipDom_refl]; exact bij_refl h.bij
    zero := tendsto_reflZero h.zero
    ray := by
      obtain ⟨g, hg, hgi, ht⟩ := h.ray
      refine ⟨fun x => -g (-x), (ray_refl s hg hgi).1, (ray_refl s hg hgi).2, fun x hx => ?_⟩
      have h1 := tendsto_reflBdry (ht (-x) ((mem_ray_opp s x).1 hx))
      rwa [refl_real] at h1
    along := by
      obtain ⟨τ, h0, hm, hi, ht⟩ := h.along
      refine ⟨τ, h0, hm, hi, fun u hu => ?_⟩
      have e : -(-(s.opp.sign * u)) = -(s.sign * u) := by rw [sign_opp]; ring
      exact tendsto_reflBdry (by rw [e]; exact ht u hu) }

theorem zipLimit_refl {s : Side} {η : ℝ → ℂ} {g : ℝ → ℝ} {F : ℂ → ℂ} (h : ZipLimit s η g F) :
    ZipLimit s.opp (Uniformizer.refl ∘ η) (fun x => -g (-x)) (fun v => Uniformizer.refl (F (Uniformizer.refl v))) :=
  { diff := diff_refl h.diff
    bij := by rw [sideComp_refl]; exact bij_refl h.bij
    zero := tendsto_reflZero h.zero
    infty := by
      have h1 : Tendsto Uniformizer.refl (cobounded ℂ) (cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        simpa using tendsto_norm_cobounded_atTop (E := ℂ)
      refine h1.comp (h.infty.comp (tendsto_inf.2 ⟨h1.mono_left inf_le_left, tendsto_principal.2 ?_⟩))
      exact eventually_inf_principal.2 (Eventually.of_forall fun z hz => refl_mem_H_iff.2 hz)
    ray := fun x hx => by
      have h1 := tendsto_reflBdry (h.ray (-x) ((mem_ray_opp s x).1 hx))
      rwa [refl_real] at h1 }

theorem sdist_refl (z w : ℂ) : sdist (pt (Uniformizer.refl z)) (pt (Uniformizer.refl w)) = sdist (pt z) (pt w) := by
  have e : ‖Uniformizer.refl z - Uniformizer.refl w‖ = ‖z - w‖ := by
    have : Uniformizer.refl z - Uniformizer.refl w = Uniformizer.refl (z - w) := by simp only [QuantumZipper.CA.Uniformizer.refl, map_sub]; ring
    rw [this, norm_refl]
  show 2 * Real.arcsin (‖Uniformizer.refl z - Uniformizer.refl w‖ / (Real.sqrt (1 + ‖Uniformizer.refl z‖ ^ 2) * Real.sqrt (1 + ‖Uniformizer.refl w‖ ^ 2)))
    = 2 * Real.arcsin (‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)))
  rw [e, norm_refl, norm_refl]

/-- **Text 11.5.** Arcs `ηn n` which converge to the simple chord `η` uniformly on compactified time in the spherical distance,
charts `F n` of their domains with `a n → ∞`, and boundary values on the ray of the side which converge pointwise to an increasing
homeomorphism `g` of the ray. Then there is one conformal map `G` onto the side of `η` with these values; it takes the other ray
in order along `η`; `F n → G` locally uniformly in `ℍ`; and the boundary values converge uniformly on every bounded interval of
the other ray which begins at `0`. -/
theorem n11_5 (s : Side) {η : ℝ → ℂ} (hη : IsSimpleChord η) {ηn : ℕ → ℝ → ℂ} {T a : ℕ → ℝ≥0∞} {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, ZipChart s (ηn n) (T n) (a n) (F n))
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → sdist (pt (ηn n t)) (pt (η t)) < ε)
    (ha : Tendsto a atTop (𝓝 ⊤)) {g : ℝ → ℝ} (hg : StrictMonoOn g s.ray) (hgi : g '' s.ray = s.ray)
    (hlim : ∀ x ∈ s.ray, Tendsto (fun n => extendFrom H (F n) (x : ℂ)) atTop (𝓝 (g x : ℂ))) :
    ∃ G : ℂ → ℂ, ZipLimit s η g G ∧ ZipChart s η ⊤ ⊤ G ∧ (∀ G', ZipLimit s η g G' → EqOn G' G H) ∧
      TendstoLocallyUniformlyOn F G atTop H ∧
      ∀ R : ℝ, TendstoUniformlyOn (fun n (u : ℝ) => extendFrom H (F n) ((-(s.sign * u) : ℝ) : ℂ))
        (fun u : ℝ => extendFrom H G ((-(s.sign * u) : ℝ) : ℂ)) atTop (Icc 0 R) := by
  have hcl : ∀ x : ℝ, (x : ℂ) ∈ closure H := fun x => by
    rw [Car.closure_H_eq_Hbar]; exact Car.ofReal_mem_Hbar x
  cases s with
  | left =>
    have hsgn : ∀ u : ℝ, -(Side.left.sign * u) = u := fun u => by simp [Side.sign]
    simp only [hsgn]
    rw [ray_left] at hg hgi hlim
    exact n11_5_left hη hF hconv ha hg hgi hlim
  | right =>
    have hsgn : ∀ u : ℝ, -(Side.right.sign * u) = -u := fun u => by simp [Side.sign]
    simp only [hsgn]
    have hF' : ∀ n, ZipChart .left (Uniformizer.refl ∘ ηn n) (T n) (a n) (fun v => Uniformizer.refl (F n (Uniformizer.refl v))) := fun n =>
      zipChart_refl (hF n)
    have hg' := ray_refl .right hg hgi
    simp only [Side.opp, ray_left] at hg'
    have hF0 : ∀ n, ∀ x : ℝ, x ∈ Side.right.ray → Tendsto (F n) (𝓝[H] (x : ℂ)) (𝓝 (extendFrom H (F n) x)) := by
      intro n x hx
      obtain ⟨gn, -, -, ht⟩ := (hF n).ray
      rw [extendFrom_eq (hcl x) (ht x hx)]; exact ht x hx
    have hlim' : ∀ x : ℝ, x < 0 → Tendsto (fun n => extendFrom H (fun v => Uniformizer.refl (F n (Uniformizer.refl v))) (x : ℂ)) atTop
        (𝓝 ((-g (-x) : ℝ) : ℂ)) := by
      intro x hx
      have hx' : -x ∈ Side.right.ray := by
        show 0 < Side.right.sign * -x
        simp [Side.sign, hx]
      have e : (fun n => extendFrom H (fun v => Uniformizer.refl (F n (Uniformizer.refl v))) (x : ℂ))
          = fun n => Uniformizer.refl (extendFrom H (F n) ((-x : ℝ) : ℂ)) :=
        funext fun n => extendFrom_eq (hcl x) (tendsto_reflBdry (hF0 n _ hx'))
      have e2 : ((-g (-x) : ℝ) : ℂ) = Uniformizer.refl (g (-x) : ℂ) := (refl_real _).symm
      rw [e, e2]
      exact (continuous_refl.tendsto _).comp (hlim _ hx')
    have hconv' : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
        sdist (pt ((Uniformizer.refl ∘ ηn n) t)) (pt ((Uniformizer.refl ∘ η) t)) < ε := fun ε hε =>
      (hconv ε hε).mono fun n h t ht => by
        show sdist (pt (Uniformizer.refl (ηn n t))) (pt (Uniformizer.refl (η t))) < ε
        rw [sdist_refl]; exact h t ht
    obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := n11_5_left (isSimpleChord_refl_comp hη) hF' hconv' ha hg'.1 hg'.2 hlim'
    set G : ℂ → ℂ := fun v => Uniformizer.refl (Φ (Uniformizer.refl v)) with hG
    have eη : (Uniformizer.refl ∘ Uniformizer.refl ∘ η) = η := funext fun t => refl_refl _
    have eg : (fun x => -(fun y => -g (-y)) (-x)) = g := funext fun x => by simp
    have h1' : ZipLimit .right η g G := by
      have h := zipLimit_refl h1
      rw [eη, eg] at h
      exact h
    have h2' : ZipChart .right η ⊤ ⊤ G := by
      have h := zipChart_refl h2
      rw [eη] at h
      exact h
    refine ⟨G, h1', h2', fun G' hG' z hz => ?_, ?_, fun R => ?_⟩
    · have h := h3 _ (zipLimit_refl hG') (refl_mem_H_iff.2 hz)
      simp only [refl_refl] at h
      show G' z = Uniformizer.refl (Φ (Uniformizer.refl z))
      rw [← h, refl_refl]
    · have hmaps : MapsTo Uniformizer.refl H H := fun z hz => refl_mem_H_iff.2 hz
      have h := (uniformContinuous_refl.comp_tendstoLocallyUniformlyOn h4).comp Uniformizer.refl hmaps
        continuous_refl.continuousOn
      have e : ∀ n, (Uniformizer.refl ∘ fun v => Uniformizer.refl (F n (Uniformizer.refl v))) ∘ Uniformizer.refl = F n := fun n =>
        funext fun z => by simp [Function.comp_def]
      simp only [e] at h
      exact h
    · have h := uniformContinuous_refl.comp_tendstoUniformlyOn (h5 R)
      obtain ⟨τ, -, -, -, ht⟩ := h2.along
      have hsl : ∀ u : ℝ, -(Side.left.sign * u) = u := fun u => by simp [Side.sign]
      simp only [hsl] at ht
      have hmem : ∀ u ∈ Icc (0 : ℝ) R, u ∈ upTo ⊤ := fun u hu => ⟨hu.1, le_top⟩
      have hev : ∀ᶠ n in atTop, ∀ u ∈ Icc (0 : ℝ) R, ∃ w, Tendsto (fun v => Uniformizer.refl (F n (Uniformizer.refl v))) (𝓝[H] (u : ℂ)) (𝓝 w) := by
        refine (ha.eventually_const_lt (ENNReal.ofReal_lt_top (r := R))).mono fun n hn u hu => ?_
        obtain ⟨τn, -, -, -, htn⟩ := (hF' n).along
        simp only [hsl] at htn
        exact ⟨_, htn u ⟨hu.1, (ENNReal.ofReal_le_ofReal hu.2).trans hn.le⟩⟩
      refine (h.congr (hev.mono fun n hn u hu => ?_)).congr_right fun u hu => ?_
      · obtain ⟨w, hw⟩ := hn u hu
        have h6 : Tendsto (F n) (𝓝[H] ((-u : ℝ) : ℂ)) (𝓝 (Uniformizer.refl w)) := by
          have h7 := tendsto_reflBdry (x := -u) (F := fun v => Uniformizer.refl (F n (Uniformizer.refl v))) (by rw [neg_neg]; exact hw)
          simpa only [refl_refl] using h7
        show Uniformizer.refl (extendFrom H (fun v => Uniformizer.refl (F n (Uniformizer.refl v))) (u : ℂ)) = extendFrom H (F n) ((-u : ℝ) : ℂ)
        rw [extendFrom_eq (hcl u) hw, extendFrom_eq (hcl (-u)) h6]
      · have h8 := ht u (hmem u hu)
        have h10 : Tendsto G (𝓝[H] ((-u : ℝ) : ℂ)) (𝓝 (η (τ u))) := by
          have h11 := tendsto_reflBdry (x := -u) (F := Φ) (by rw [neg_neg]; exact h8)
          simpa only [Function.comp_apply, refl_refl] using h11
        show Uniformizer.refl (extendFrom H Φ (u : ℂ)) = extendFrom H G ((-u : ℝ) : ℂ)
        rw [extendFrom_eq (hcl u) h8, extendFrom_eq (hcl (-u)) h10]
        simp only [Function.comp_apply, refl_refl]

end MoT.Num
