import Mathlib

/-!
# Node 19.N19.5, helper: a Borel function on a quotient by a group action

`Y` is standard Borel, `act : G × Y → Y` is a Borel family of maps with standard Borel parameters whose orbit relation `R`
is an equivalence. The quotient `Quot R` carries the quotient `σ`-algebra; it need not be countably separated. Suppose that
a real random variable `D` on a standard Borel space is almost surely some function `F`, **not assumed measurable**, of the
class of `p` and of a real number `u`, and that the law of `(p, u)` is absolutely continuous with respect to `μ ⊗ Lebesgue`.
Then `D` is almost surely a **measurable** function of the class of `p` and of `u`.

Proof: the values of `D` below and above a level give two disjoint analytic sets with disjoint saturations; these are
separated by an invariant Borel set; so `D` is an invariant Borel function `g` of `(p, u)`. For a product measure every such
`g` is almost everywhere equal to its conditional expectation given the class of `p` and `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace MoT.Pf.S19_N5b

variable {G Y Z : Type*} [MeasurableSpace G] [StandardBorelSpace G] [MeasurableSpace Y] [StandardBorelSpace Y]
  [MeasurableSpace Z] [StandardBorelSpace Z]

/-! ### Separation by invariant sets -/

/-- Two sets with disjoint saturations, the first with analytic saturation, are separated by an invariant Borel set. -/
lemma invariant_separation [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] {act : G × Y → Y} (hact : Measurable act)
    (hrefl : ∀ y : Y, ∃ a : G, act (a, y) = y) (hsymm : ∀ (y : Y) (a : G), ∃ b : G, act (b, act (a, y)) = y)
    (htrans : ∀ (y : Y) (a b : G), ∃ c : G, act (c, y) = act (b, act (a, y)))
    {S T : Set (Y × ℝ)} (hT : AnalyticSet T) (hdisj : ∀ y ∈ S, ∀ a : G, (act (a, y.1), y.2) ∉ T)
    (hSsat : AnalyticSet {z : Y × ℝ | ∃ y ∈ S, ∃ a : G, z = (act (a, y.1), y.2)}) :
    ∃ B : Set (Y × ℝ), MeasurableSet B ∧ S ⊆ B ∧ Disjoint T B ∧
      ∀ (y : Y × ℝ) (a : G), y ∈ B → (act (a, y.1), y.2) ∈ B := by
  set sat : Set (Y × ℝ) → Set (Y × ℝ) := fun B => {z | ∃ y ∈ B, ∃ a : G, z = (act (a, y.1), y.2)} with hsat
  have han : ∀ B : Set (Y × ℝ), MeasurableSet B → AnalyticSet (sat B) := by
    intro B hB
    have : sat B = (fun x : G × (Y × ℝ) => (act (x.1, x.2.1), x.2.2)) '' (univ ×ˢ B) := by
      ext z
      constructor
      · rintro ⟨y, hy, a, rfl⟩
        exact ⟨(a, y), ⟨mem_univ _, hy⟩, rfl⟩
      · rintro ⟨⟨a, y⟩, ⟨-, hy⟩, rfl⟩
        exact ⟨y, hy, a, rfl⟩
    rw [this]
    exact (MeasurableSet.univ.prod hB).analyticSet_image
      ((hact.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))
  have hself : ∀ B : Set (Y × ℝ), B ⊆ sat B := by
    intro B y hy
    obtain ⟨a, ha⟩ := hrefl y.1
    exact ⟨y, hy, a, by rw [ha]⟩
  have step : ∀ B : Set (Y × ℝ), AnalyticSet (sat B) → Disjoint (sat B) T →
      ∃ B' : Set (Y × ℝ), MeasurableSet B' ∧ sat B ⊆ B' ∧ Disjoint (sat B') T := by
    intro B hB hBT
    have hsatsat : ∀ z ∈ sat B, ∀ a : G, (act (a, z.1), z.2) ∈ sat B := by
      rintro z ⟨y, hy, b, rfl⟩ a
      obtain ⟨c, hc⟩ := htrans y.1 b a
      exact ⟨y, hy, c, by simp only [hc]⟩
    obtain ⟨B', h1, h2, h3⟩ := hB.measurablySeparable hT hBT
    have hd : Disjoint (sat B) (sat B'ᶜ) := by
      rw [Set.disjoint_left]
      rintro z hz ⟨y, hy, a, rfl⟩
      obtain ⟨b, hb⟩ := hsymm y.1 a
      have : (act (b, act (a, y.1)), y.2) ∈ sat B := hsatsat _ hz b
      rw [hb] at this
      exact hy (h1 this)
    obtain ⟨C, hC1, hC2, hC3⟩ := hB.measurablySeparable (han _ h3.compl) hd
    refine ⟨C ∩ B', hC3.inter h3, fun z hz => ⟨hC1 hz, h1 hz⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨y, hy, a, rfl⟩ hzT
    have : (act (a, y.1), y.2) ∈ B' := by
      by_contra hcon
      obtain ⟨b, hb⟩ := hsymm y.1 a
      have hy' : y ∈ sat B'ᶜ := ⟨(act (a, y.1), y.2), hcon, b, by simp only [hb]⟩
      exact (Set.disjoint_left.1 hC2 hy') hy.1
    exact (Set.disjoint_left.1 h2 hzT) this
  have h0 : Disjoint (sat S) T := by
    rw [Set.disjoint_left]
    rintro z ⟨y, hy, a, rfl⟩ hzT
    exact hdisj y hy a hzT
  obtain ⟨B1, hB1m, hB1s, hB1d⟩ := step S hSsat h0
  have nxt : ∀ B : {B : Set (Y × ℝ) // MeasurableSet B ∧ Disjoint (sat B) T},
      ∃ B' : {B : Set (Y × ℝ) // MeasurableSet B ∧ Disjoint (sat B) T}, sat B.1 ⊆ B'.1 := by
    intro B
    obtain ⟨B', h1, h2, h3⟩ := step B.1 (han _ B.2.1) B.2.2
    exact ⟨⟨B', h1, h3⟩, h2⟩
  choose next hnext using nxt
  set seq : ℕ → {B : Set (Y × ℝ) // MeasurableSet B ∧ Disjoint (sat B) T} := fun n =>
    Nat.rec ⟨B1, hB1m, hB1d⟩ (fun _ B => next B) n with hseq
  have hstep : ∀ n, sat (seq n).1 ⊆ (seq (n + 1)).1 := fun n => hnext (seq n)
  refine ⟨⋃ n, (seq n).1, MeasurableSet.iUnion fun n => (seq n).2.1,
    fun y hy => mem_iUnion.2 ⟨0, hB1s (hself S hy)⟩, ?_, ?_⟩
  · rw [Set.disjoint_iUnion_right]
    intro n
    exact ((seq n).2.2.mono_left (hself _)).symm
  · intro y a hy
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨n + 1, hstep n ⟨y, hn, a, rfl⟩⟩

/-! ### The Borel version -/

lemma integral_mul_condExp {α : Type*} {m' m0 : MeasurableSpace α} {ν : Measure α} [IsFiniteMeasure ν] (hm : m' ≤ m0)
    {f g : α → ℝ} (hf : StronglyMeasurable[m'] f) (hfg : Integrable (f * g) ν) (hg : Integrable g ν) :
    ∫ x, f x * g x ∂ν = ∫ x, f x * (ν[g|m']) x ∂ν := by
  calc ∫ x, f x * g x ∂ν = ∫ x, (ν[f * g|m']) x ∂ν := (integral_condExp hm (f := f * g)).symm
    _ = ∫ x, f x * (ν[g|m']) x ∂ν := integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf hfg hg)

/-- The sets of `Y` which are unions of classes, as far as the quotient `σ`-algebra sees them. -/
@[instance_reducible]
def sigQ (R : Y → Y → Prop) : MeasurableSpace Y := MeasurableSpace.comap (Quot.mk R) inferInstance

/-- The same, with a real variable kept. -/
@[instance_reducible]
def sigQR (R : Y → Y → Prop) : MeasurableSpace (Y × ℝ) :=
  MeasurableSpace.comap (fun y : Y × ℝ => (Quot.mk R y.1, y.2)) inferInstance

omit [StandardBorelSpace Y] in
/-- A measurable function of `(y, u)` that is invariant in `y` is, for a product measure, almost everywhere a measurable
function of the class of `y` and of `u`. -/
lemma ae_eq_quot {R : Y → Y → Prop} (μ : Measure Y) [IsFiniteMeasure μ] (ν : Measure ℝ) [IsFiniteMeasure ν]
    {φ : Y × ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, ‖φ y‖ ≤ C)
    (hinv : ∀ (y y' : Y) (u : ℝ), R y y' → φ (y, u) = φ (y', u)) :
    ∃ h : Quot R × ℝ → ℝ, Measurable h ∧ ∀ᵐ y ∂μ.prod ν, φ y = h (Quot.mk R y.1, y.2) := by
  set q : Y × ℝ → Quot R × ℝ := fun y => (Quot.mk R y.1, y.2) with hq
  have hmk : Measurable (Quot.mk R) := measurable_iff_le_map.2 le_rfl
  have hqm : Measurable q := (hmk.comp measurable_fst).prodMk measurable_snd
  have hm2 : sigQR R ≤ (inferInstance : MeasurableSpace (Y × ℝ)) := Measurable.comap_le hqm
  have hm1 : sigQ R ≤ (inferInstance : MeasurableSpace Y) := Measurable.comap_le hmk
  have hφi : Integrable φ (μ.prod ν) := Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hC)
  set V : Y × ℝ → ℝ := (μ.prod ν)[φ|sigQR R] with hV
  have hVm : StronglyMeasurable[sigQR R] V := stronglyMeasurable_condExp
  have hVi : Integrable V (μ.prod ν) := integrable_condExp
  obtain ⟨h, hh, hVh⟩ : ∃ h : Quot R × ℝ → ℝ, Measurable h ∧ V = h ∘ q := hVm.measurable.exists_eq_measurable_comp
  refine ⟨h, hh, ?_⟩
  have hsec : ∀ u : ℝ, StronglyMeasurable[sigQ R] fun y => φ (y, u) := by
    intro u
    let f : Quot R → ℝ := Quot.lift (fun y => φ (y, u)) fun y y' hr => hinv y y' u hr
    have hf : Measurable f := fun B hB => (hφ.comp (measurable_id.prodMk measurable_const)) hB
    have : (fun y => φ (y, u)) = f ∘ Quot.mk R := rfl
    rw [this]
    exact (hf.comp (comap_measurable (Quot.mk R))).stronglyMeasurable
  have hVsec : ∀ u : ℝ, StronglyMeasurable[sigQ R] fun y => V (y, u) := by
    intro u
    have : (fun y => V (y, u)) = (fun x => h (x, u)) ∘ Quot.mk R := by
      funext y; rw [hVh]; rfl
    rw [this]
    exact ((hh.comp (measurable_id.prodMk measurable_const)).comp (comap_measurable (Quot.mk R))).stronglyMeasurable
  have rect : ∀ (A : Set Y) (t : Set ℝ), MeasurableSet A → MeasurableSet t →
      ∫ y in A ×ˢ t, φ y ∂μ.prod ν = ∫ y in A ×ˢ t, V y ∂μ.prod ν := by
    intro A t hA ht
    set ψ : Y → ℝ := μ[A.indicator (fun _ => (1 : ℝ))|sigQ R] with hψ
    have hψm : StronglyMeasurable[sigQ R] ψ := stronglyMeasurable_condExp
    have hψi : Integrable ψ μ := integrable_condExp
    have h1i : Integrable (A.indicator (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator hA
    set w : Y × ℝ → ℝ := fun y => ψ y.1 * t.indicator (fun _ => (1 : ℝ)) y.2 with hw
    have hwm : StronglyMeasurable[sigQR R] w := by
      obtain ⟨χ, hχ, hψχ⟩ : ∃ χ : Quot R → ℝ, Measurable χ ∧ ψ = χ ∘ Quot.mk R :=
        hψm.measurable.exists_eq_measurable_comp
      have : w = (fun x : Quot R × ℝ => χ x.1 * t.indicator (fun _ => (1 : ℝ)) x.2) ∘ q := by
        funext y; simp only [hw, hψχ]; rfl
      rw [this]
      exact (((hχ.comp measurable_fst).mul ((measurable_const.indicator ht).comp measurable_snd)).comp
        (comap_measurable q)).stronglyMeasurable
    have hwi : Integrable w (μ.prod ν) := hψi.mul_prod ((integrable_const 1).indicator ht)
    -- in each section, the indicator of `A` may be replaced by its conditional expectation
    have key : ∀ f : Y × ℝ → ℝ, Integrable f (μ.prod ν) → (∀ u, StronglyMeasurable[sigQ R] fun y => f (y, u)) →
        (∀ᵐ u ∂ν, Integrable (fun y => f (y, u)) μ) → ∫ y in A ×ˢ t, f y ∂μ.prod ν = ∫ y, w y * f y ∂μ.prod ν := by
      intro f hf hfm hfi
      have hwf : Integrable (fun y => w y * f y) (μ.prod ν) := by
        have hb : ∀ᵐ y ∂μ.prod ν, ‖w y‖ ≤ 1 := by
          have hψb : ∀ᵐ x ∂μ, |ψ x| ≤ (1 : ℝ) := by
            refine ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ fun x => ?_)
            by_cases hx : x ∈ A <;> simp [hx]
          have : ∀ᵐ y ∂μ.prod ν, |ψ y.1| ≤ (1 : ℝ) := Measure.quasiMeasurePreserving_fst.ae hψb
          filter_upwards [this] with y hy
          rw [hw, norm_mul]
          refine mul_le_one₀ (by simpa using hy) (norm_nonneg _) ?_
          by_cases hyt : y.2 ∈ t <;> simp [hyt]
        exact hf.bdd_mul hwi.aestronglyMeasurable hb
      rw [← integral_indicator (hA.prod ht), integral_prod_symm _ (hf.indicator (hA.prod ht)),
        integral_prod_symm _ hwf]
      refine integral_congr_ae ?_
      filter_upwards [hfi] with u hu
      have e1 : (fun y => (A ×ˢ t).indicator f (y, u)) =
          fun y => t.indicator (fun _ => (1 : ℝ)) u * (f (y, u) * A.indicator (fun _ => (1 : ℝ)) y) := by
        funext y
        by_cases h1 : y ∈ A <;> by_cases h2 : u ∈ t <;> simp [h1, h2]
      have e2 : (fun y => w (y, u) * f (y, u)) =
          fun y => t.indicator (fun _ => (1 : ℝ)) u * (f (y, u) * ψ y) := by
        funext y; simp only [hw]; ring
      rw [e1, e2, integral_const_mul, integral_const_mul]
      congr 1
      refine integral_mul_condExp hm1 (hfm u) ?_ h1i
      have : ((fun y => f (y, u)) * A.indicator fun _ => (1 : ℝ)) = A.indicator fun y => f (y, u) := by
        funext y
        by_cases h1 : y ∈ A <;> simp [h1]
      rw [this]
      exact hu.indicator hA
    rw [key φ hφi hsec (hφi.prod_left_ae), key V hVi hVsec (hVi.prod_left_ae)]
    have hwφ : Integrable (w * φ) (μ.prod ν) := by
      rw [mul_comm]
      exact hwi.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ hC)
    exact integral_mul_condExp hm2 hwm hwφ hφi
  have all : ∀ s : Set (Y × ℝ), MeasurableSet s → ∫ y in s, φ y ∂μ.prod ν = ∫ y in s, V y ∂μ.prod ν := by
    have tot : ∫ y, φ y ∂μ.prod ν = ∫ y, V y ∂μ.prod ν := (integral_condExp hm2).symm
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
    | empty => simp
    | basic s hs =>
      obtain ⟨A, hA, t, ht, rfl⟩ := hs
      exact rect A t hA ht
    | compl s hs ih =>
      rw [setIntegral_compl hs hφi, setIntegral_compl hs hVi, ih, tot]
    | iUnion f hd hm ih =>
      rw [integral_iUnion hm hd hφi.integrableOn, integral_iUnion hm hd hVi.integrableOn]
      exact tsum_congr ih
  have := Integrable.ae_eq_of_forall_setIntegral_eq φ V hφi hVi fun s hs _ => all s hs
  filter_upwards [this] with y hy
  rw [hy, hVh]; rfl

/-- **The Borel version.** -/
theorem borel_on_quotient {act : G × Y → Y} (hact : Measurable act) {R : Y → Y → Prop}
    (hR : ∀ y y' : Y, R y y' ↔ ∃ a : G, act (a, y) = y') (heq : Equivalence R) (μ : Measure Y) [IsFiniteMeasure μ]
    (m : Measure Z) {p : Z → Y} {u D : Z → ℝ} (hp : Measurable p) (hu : Measurable u) (hD : Measurable D)
    (hac : (m.map fun z => (p z, u z)) ≪ μ.prod volume) {F : Quot R → ℝ → ℝ}
    (hF : ∀ᵐ z ∂m, D z = F (Quot.mk R (p z)) (u z)) :
    ∃ H : Quot R × ℝ → ℝ, Measurable H ∧ ∀ᵐ z ∂m, D z = H (Quot.mk R (p z), u z) := by
  classical
  let := upgradeStandardBorel Y
  have hrefl : ∀ y : Y, ∃ a : G, act (a, y) = y := fun y => (hR y y).1 (heq.refl y)
  have hsymm : ∀ (y : Y) (a : G), ∃ b : G, act (b, act (a, y)) = y := fun y a =>
    (hR _ _).1 (heq.symm ((hR y _).2 ⟨a, rfl⟩))
  have htrans : ∀ (y : Y) (a b : G), ∃ c : G, act (c, y) = act (b, act (a, y)) := fun y a b =>
    (hR _ _).1 (heq.trans ((hR y _).2 ⟨a, rfl⟩) ((hR _ _).2 ⟨b, rfl⟩))
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hF)
  have hoff : ∀ z, z ∉ N → D z = F (Quot.mk R (p z)) (u z) := fun z hz => by
    by_contra hc
    exact hz (hNsub hc)
  set k : Z → Y × ℝ := fun z => (p z, u z) with hk
  have hkm : Measurable k := hp.prodMk hu
  have sep : ∀ c : ℚ, ∃ B : Set (Y × ℝ), MeasurableSet B ∧ (∀ (y : Y × ℝ) (a : G), y ∈ B → (act (a, y.1), y.2) ∈ B) ∧
      ∀ z, z ∉ N → (k z ∈ B ↔ D z < c) := by
    intro c
    set M1 : Set Z := Nᶜ ∩ {z | D z < c} with hM1
    set M2 : Set Z := Nᶜ ∩ {z | (c : ℝ) ≤ D z} with hM2
    have h1m : MeasurableSet M1 := hNm.compl.inter (measurableSet_lt hD measurable_const)
    have h2m : MeasurableSet M2 := hNm.compl.inter (measurableSet_le measurable_const hD)
    have hT : AnalyticSet (k '' M2) := h2m.analyticSet_image hkm
    have hdisj : ∀ y ∈ k '' M1, ∀ a : G, (act (a, y.1), y.2) ∉ k '' M2 := by
      rintro y ⟨z1, hz1, rfl⟩ a ⟨z2, hz2, he⟩
      have he1 : p z2 = act (a, p z1) := congrArg Prod.fst he
      have he2 : u z2 = u z1 := congrArg Prod.snd he
      have hq : Quot.mk R (p z1) = Quot.mk R (p z2) := Quot.sound ((hR _ _).2 ⟨a, he1.symm⟩)
      have : D z1 = D z2 := by rw [hoff z1 hz1.1, hoff z2 hz2.1, hq, he2]
      exact absurd (lt_of_le_of_lt hz2.2 (this ▸ hz1.2 : D z2 < c)) (lt_irrefl _)
    have hSsat : AnalyticSet {z : Y × ℝ | ∃ y ∈ k '' M1, ∃ a : G, z = (act (a, y.1), y.2)} := by
      have : {z : Y × ℝ | ∃ y ∈ k '' M1, ∃ a : G, z = (act (a, y.1), y.2)} =
          (fun x : G × Z => (act (x.1, (k x.2).1), (k x.2).2)) '' (univ ×ˢ M1) := by
        ext w
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, a, rfl⟩
          exact ⟨(a, z), ⟨mem_univ _, hz⟩, rfl⟩
        · rintro ⟨⟨a, z⟩, ⟨-, hz⟩, rfl⟩
          exact ⟨k z, ⟨z, hz, rfl⟩, a, rfl⟩
      rw [this]
      exact (MeasurableSet.univ.prod h1m).analyticSet_image
        ((hact.comp (measurable_fst.prodMk (measurable_fst.comp (hkm.comp measurable_snd)))).prodMk
          (measurable_snd.comp (hkm.comp measurable_snd)))
    obtain ⟨B, hBm, hSB, hTB, hBinv⟩ := invariant_separation hact hrefl hsymm htrans hT hdisj hSsat
    refine ⟨B, hBm, hBinv, fun z hz => ⟨fun hzB => ?_, fun hzc => hSB ⟨z, ⟨hz, hzc⟩, rfl⟩⟩⟩
    by_contra hc
    exact (Set.disjoint_left.1 hTB ⟨z, ⟨hz, not_lt.1 hc⟩, rfl⟩) hzB
  choose B hBm hBinv hBz using sep
  set g : Y × ℝ → ℝ := fun y => (⨅ c : ℚ, if y ∈ B c then ((c : ℝ) : EReal) else ⊤).toReal with hg
  have hgm : Measurable g :=
    (Measurable.iInf fun c => Measurable.ite (hBm c) measurable_const measurable_const).ereal_toReal
  have hginv : ∀ (y y' : Y) (v : ℝ), R y y' → g (y, v) = g (y', v) := by
    intro y y' v hr
    obtain ⟨a, ha⟩ := (hR _ _).1 hr
    obtain ⟨b, hb⟩ := (hR _ _).1 (heq.symm hr)
    have : ∀ c, ((y, v) ∈ B c ↔ (y', v) ∈ B c) := fun c =>
      ⟨fun h => by simpa only [ha] using hBinv c (y, v) a h,
        fun h => by simpa only [hb] using hBinv c (y', v) b h⟩
    simp only [hg, this]
  have hgD : ∀ z, z ∉ N → g (k z) = D z := by
    intro z hz
    have : (⨅ c : ℚ, if k z ∈ B c then ((c : ℝ) : EReal) else ⊤) = ((D z : ℝ) : EReal) := by
      refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_) (le_iInf fun c => ?_)
      · obtain ⟨c, h1, h2⟩ := EReal.exists_rat_btwn_of_lt ha
        have h1' : D z < c := EReal.coe_lt_coe_iff.1 h1
        refine (iInf_le _ c).trans ?_
        rw [if_pos ((hBz c z hz).2 h1')]
        exact h2.le
      · split_ifs with h
        · exact EReal.coe_le_coe_iff.2 ((hBz c z hz).1 h).le
        · exact le_top
    simp only [hg, this, EReal.toReal_coe]
  set ν : Measure ℝ := gaussianReal 0 1 with hν
  obtain ⟨h, hh, hae⟩ := ae_eq_quot (R := R) μ ν (φ := fun y => Real.arctan (g y))
    (Real.measurable_arctan.comp hgm) (C := Real.pi / 2)
    (fun y => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
    (fun y y' v hr => by simp only [hginv y y' v hr])
  refine ⟨fun x => Real.tan (h x), ?_, ?_⟩
  · have htan : Measurable Real.tan := by
      have : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
      rw [this]
      exact Real.measurable_sin.div Real.measurable_cos
    exact htan.comp hh
  have hac' : (m.map k) ≪ μ.prod ν :=
    hac.trans (Measure.AbsolutelyContinuous.rfl.prod (gaussianReal_absolutelyContinuous' 0 one_ne_zero))
  have h1 := ae_of_ae_map hkm.aemeasurable (hac'.ae_le hae)
  have h2 : ∀ᵐ z ∂m, z ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [h1, h2] with z hz hzN
  rw [← hz, Real.tan_arctan, hgD z hzN]

/-! ### Carrying the identity to another measure -/

/-- **Transfer.** Suppose `D = F (class of p, u)` almost surely under `m` and `D' = F (class of p', u')` under `m'`, with one
and the same arbitrary `F`, and `D = H (class of p, u)` under `m` with `H` measurable. If `m'` gives no mass to those
invariant Borel sets which `m` does not see, then `D' = H (class of p', u')` under `m'`. -/
theorem transfer {Z' : Type*} [MeasurableSpace Z'] [StandardBorelSpace Z'] {act : G × Y → Y} (hact : Measurable act)
    {R : Y → Y → Prop} (hR : ∀ y y' : Y, R y y' ↔ ∃ a : G, act (a, y) = y') (heq : Equivalence R)
    (m : Measure Z) (m' : Measure Z') {p : Z → Y} {u D : Z → ℝ} {p' : Z' → Y} {u' D' : Z' → ℝ}
    (hp : Measurable p) (hu : Measurable u) (hD : Measurable D) (hp' : Measurable p') (hu' : Measurable u')
    (hD' : Measurable D') {F : Quot R → ℝ → ℝ} (hF : ∀ᵐ z ∂m, D z = F (Quot.mk R (p z)) (u z))
    (hF' : ∀ᵐ z ∂m', D' z = F (Quot.mk R (p' z)) (u' z)) {H : Quot R × ℝ → ℝ} (hH : Measurable H)
    (hDH : ∀ᵐ z ∂m, D z = H (Quot.mk R (p z), u z))
    (hnull : ∀ B : Set (Y × ℝ), MeasurableSet B → (∀ (y : Y × ℝ) (a : G), y ∈ B → (act (a, y.1), y.2) ∈ B) →
      m {z | (p z, u z) ∈ B} = 0 → m' {z | (p' z, u' z) ∈ B} = 0) :
    ∀ᵐ z ∂m', D' z = H (Quot.mk R (p' z), u' z) := by
  let := upgradeStandardBorel Y
  have hrefl : ∀ y : Y, ∃ a : G, act (a, y) = y := fun y => (hR y y).1 (heq.refl y)
  have hsymm : ∀ (y : Y) (a : G), ∃ b : G, act (b, act (a, y)) = y := fun y a =>
    (hR _ _).1 (heq.symm ((hR y _).2 ⟨a, rfl⟩))
  have htrans : ∀ (y : Y) (a b : G), ∃ c : G, act (c, y) = act (b, act (a, y)) := fun y a b =>
    (hR _ _).1 (heq.trans ((hR y _).2 ⟨a, rfl⟩) ((hR _ _).2 ⟨b, rfl⟩))
  have hmk : Measurable (Quot.mk R) := measurable_iff_le_map.2 le_rfl
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hF.and hDH))
  obtain ⟨N', hNsub', hNm', hN0'⟩ := exists_measurable_superset_of_null (ae_iff.1 hF')
  have hoff : ∀ z, z ∉ N → D z = F (Quot.mk R (p z)) (u z) ∧ D z = H (Quot.mk R (p z), u z) := fun z hz => by
    by_contra hc
    exact hz (hNsub hc)
  have hoff' : ∀ z, z ∉ N' → D' z = F (Quot.mk R (p' z)) (u' z) := fun z hz => by
    by_contra hc
    exact hz (hNsub' hc)
  set k : Z → Y × ℝ := fun z => (p z, u z) with hk
  set k' : Z' → Y × ℝ := fun z => (p' z, u' z) with hk'
  have hkm : Measurable k := hp.prodMk hu
  have hkm' : Measurable k' := hp'.prodMk hu'
  set bad : Set Z' := N'ᶜ ∩ {z | D' z ≠ H (Quot.mk R (p' z), u' z)} with hbad
  have hbm : MeasurableSet bad :=
    hNm'.compl.inter (measurableSet_eq_fun hD' (hH.comp ((hmk.comp hp').prodMk hu'))).compl
  have hT : AnalyticSet (k '' Nᶜ) := hNm.compl.analyticSet_image hkm
  have hdisj : ∀ y ∈ k' '' bad, ∀ a : G, (act (a, y.1), y.2) ∉ k '' Nᶜ := by
    rintro y ⟨z1, hz1, rfl⟩ a ⟨z2, hz2, he⟩
    have he1 : p z2 = act (a, p' z1) := congrArg Prod.fst he
    have he2 : u z2 = u' z1 := congrArg Prod.snd he
    have hq : Quot.mk R (p' z1) = Quot.mk R (p z2) := Quot.sound ((hR _ _).2 ⟨a, he1.symm⟩)
    refine hz1.2 ?_
    rw [hoff' z1 hz1.1, hq, ← he2, ← (hoff z2 hz2).1]
    exact (hoff z2 hz2).2
  have hSsat : AnalyticSet {z : Y × ℝ | ∃ y ∈ k' '' bad, ∃ a : G, z = (act (a, y.1), y.2)} := by
    have : {z : Y × ℝ | ∃ y ∈ k' '' bad, ∃ a : G, z = (act (a, y.1), y.2)} =
        (fun x : G × Z' => (act (x.1, (k' x.2).1), (k' x.2).2)) '' (univ ×ˢ bad) := by
      ext w
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, a, rfl⟩
        exact ⟨(a, z), ⟨mem_univ _, hz⟩, rfl⟩
      · rintro ⟨⟨a, z⟩, ⟨-, hz⟩, rfl⟩
        exact ⟨k' z, ⟨z, hz, rfl⟩, a, rfl⟩
    rw [this]
    exact (MeasurableSet.univ.prod hbm).analyticSet_image
      ((hact.comp (measurable_fst.prodMk (measurable_fst.comp (hkm'.comp measurable_snd)))).prodMk
        (measurable_snd.comp (hkm'.comp measurable_snd)))
  obtain ⟨B, hBm, hSB, hTB, hBinv⟩ := invariant_separation hact hrefl hsymm htrans hT hdisj hSsat
  have h0 : m {z | k z ∈ B} = 0 := by
    refine measure_mono_null (fun z hz => ?_) hN0
    by_contra hc
    exact Set.disjoint_left.1 hTB ⟨z, hc, rfl⟩ hz
  have h0' : m' bad = 0 := measure_mono_null (fun z hz => hSB ⟨z, hz, rfl⟩) (hnull B hBm hBinv h0)
  refine ae_iff.2 (measure_mono_null (fun z hz => ?_) (measure_union_null hN0' h0'))
  by_cases h : z ∈ N'
  · exact Or.inl h
  · exact Or.inr ⟨h, hz⟩

end MoT.Pf.S19_N5b
