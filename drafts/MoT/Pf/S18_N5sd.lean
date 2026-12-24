/-
The walks from a point of the plane and their reparametrizations: what a continuous injective map of the sphere keeps of two
walks.
-/
import MoT.Pf.S18_N5sb
import IGBlueprint.Lib.N34_4NoStall
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N77_4Narrow

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical Topology

namespace MoT.Pf.S18_N5s

open IGBlueprint.Lib.N60_4Fin (run_cont)

local notation "I" => unitInterval

lemma map_eq_ofFun (A : Curve) (f : Sph → Sph) : A.map f = Curve.ofFun (f ∘ A.run) := rfl

/-- A thin curve read through a continuous injective map is the same curve up to an increasing change of time. -/
lemma map_run {B : Curve} (hB : Thin B) {f : Sph → Sph} (hf : Continuous f) (hinj : Function.Injective f) :
    ∃ Φ : ℝ → ℝ, StrictMonoOn Φ (Icc 0 1) ∧ ContinuousOn Φ (Icc 0 1) ∧ Φ 0 = 0 ∧ Φ 1 = 1 ∧
      ∀ a ∈ Icc (0 : ℝ) 1, (B.map f).run (Φ a) = f (B.run a) := by
  let q : RawCurve := ⟨fun u => f (B.run u), (hf.comp_continuousOn (run_cont B).continuousOn).domRestrict⟩
  have hBq : B.map f = Curve.ofRaw q := by
    rw [map_eq_ofFun]
    exact IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw fun _ => rfl
  have h01 : ∀ a b : I, a < b → ¬ ∀ t ∈ Icc a b, q t = q a := by
    intro a b hab h
    refine not_const hB (a := a) (b := b) a.2.1 hab b.2.2 fun x hx => ?_
    have hxI : x ∈ unitInterval := ⟨a.2.1.trans hx.1, hx.2.trans b.2.2⟩
    exact hinj (h ⟨x, hxI⟩ ⟨hx.1, hx.2⟩)
  have hnt : (B.map f).Nontrivial := by
    show (B.map f).trace.Nontrivial
    rw [hBq, IGBlueprint.Lib.N19_2.trace_ofRaw]
    have := h01 0 1 zero_lt_one
    push Not at this
    obtain ⟨t, -, ht⟩ := this
    exact ⟨q t, mem_range_self _, q 0, mem_range_self _, ht⟩
  have h02 : ∀ a b : I, a < b → ¬ ∀ t ∈ Icc a b, (B.map f).rep t = (B.map f).rep a := by
    intro a b hab h
    obtain ⟨x, hx, hne⟩ := IGBlueprint.Lib.N27_5.rep_no_constant hnt a b hab
    exact hne (h x hx)
  have h0 : matchCost q (B.map f).rep = 0 := by
    refine IGBlueprint.Lib.N24_5.matchCost_zero_of_eq ?_
    rw [IGBlueprint.Lib.CurveMeas.ofRaw_rep, hBq]
  obtain ⟨e, he⟩ := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.exists_orderIso_of_matchCost h0 h01 h02
  have e0 : e 0 = 0 := by
    have : (0 : I) = ⊥ := rfl
    rw [this, e.map_bot]
  have e1 : e 1 = 1 := by
    have : (1 : I) = ⊤ := rfl
    rw [this, e.map_top]
  let Φ : ℝ → ℝ := fun x => (e (projIcc (0 : ℝ) 1 zero_le_one x) : ℝ)
  have hΦ : ∀ x (hx : x ∈ unitInterval), Φ x = (e ⟨x, hx⟩ : ℝ) := fun x hx => by
    simp only [Φ, projIcc_of_mem zero_le_one hx]
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hΦ x hx, hΦ y hy]
    exact e.strictMono (show (⟨x, hx⟩ : I) < ⟨y, hy⟩ from hxy)
  · exact (continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)).continuousOn
  · rw [hΦ 0 unitInterval.zero_mem]
    exact congrArg Subtype.val e0
  · rw [hΦ 1 unitInterval.one_mem]
    exact congrArg Subtype.val e1
  · intro a ha
    rw [hΦ a ha, IGBlueprint.Lib.N1_2.run_eq_rep]
    exact he ⟨a, ha⟩

lemma map_surj {Φ : ℝ → ℝ} (hc : ContinuousOn Φ (Icc 0 1)) (h0 : Φ 0 = 0) (h1 : Φ 1 = 1) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : ∃ a ∈ Icc (0 : ℝ) 1, Φ a = y := by
  have := intermediate_value_Icc zero_le_one hc
  rw [h0, h1] at this
  exact this hy

lemma map_mem {Φ : ℝ → ℝ} (hm : StrictMonoOn Φ (Icc 0 1)) (h0 : Φ 0 = 0) (h1 : Φ 1 = 1) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) : Φ a ∈ Ioo (0 : ℝ) 1 := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have haI : a ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ha
  have l := hm h00 haI ha.1
  have r := hm haI h11 ha.2
  rw [h0] at l
  rw [h1] at r
  exact ⟨l, r⟩

lemma thin_map {B : Curve} (hB : Thin B) {f : Sph → Sph} (hf : Continuous f) (hinj : Function.Injective f) :
    Thin (B.map f) := by
  obtain ⟨Φ, hm, hc, h0, h1, he⟩ := map_run hB hf hinj
  intro x
  have hsub : {a ∈ Ioo (0 : ℝ) 1 | (B.map f).run a = x} ⊆
      ⋃ y ∈ {y | f y = x}, Φ '' {a ∈ Ioo (0 : ℝ) 1 | B.run a = y} := by
    rintro b ⟨hb, hbx⟩
    obtain ⟨a, ha, rfl⟩ := map_surj hc h0 h1 (Ioo_subset_Icc_self hb)
    have haI : a ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ha.1 fun h => ?_, lt_of_le_of_ne ha.2 fun h => ?_⟩
      · rw [← h, h0] at hb
        exact lt_irrefl _ hb.1
      · rw [h, h1] at hb
        exact lt_irrefl _ hb.2
    rw [he a ha] at hbx
    exact mem_iUnion₂.2 ⟨B.run a, hbx, mem_image_of_mem _ ⟨haI, rfl⟩⟩
  have hsing : {y | f y = x}.Subsingleton := fun y hy y' hy' => hinj (hy.trans hy'.symm)
  exact (hsing.countable.biUnion fun y _ => (hB y).image _).mono hsub

/-- The tails of two curves meet, and the first curve stays in `U` until then. -/
def InU (U : Set Sph) (A B : Curve) : Prop := ∃ p ∈ A.tailPairs B, ∀ a ∈ Icc (0 : ℝ) p.1, A.run a ∈ U

lemma InU.mono {U V : Set Sph} {A B : Curve} (h : InU U A B) (hUV : U ⊆ V) : InU V A B := by
  obtain ⟨p, hp, hU⟩ := h
  exact ⟨p, hp, fun a ha => hUV (hU a ha)⟩

lemma InU.map {U : Set Sph} {A B : Curve} (hA : Thin A) (hB : Thin B) {f : Sph → Sph} (hf : Continuous f)
    (hinj : Function.Injective f) (h : InU U A B) : InU (f '' U) (A.map f) (B.map f) := by
  obtain ⟨⟨p, q⟩, ⟨hp, hq, he⟩, hU⟩ := h
  dsimp only at hp hq he hU
  obtain ⟨Φ, hm, hc, h0, h1, hΦ⟩ := map_run hA hf hinj
  obtain ⟨Ψ, hm', hc', h0', h1', hΨ⟩ := map_run hB hf hinj
  have key : ∀ (C : Curve) (χ : ℝ → ℝ), StrictMonoOn χ (Icc 0 1) → ContinuousOn χ (Icc 0 1) → χ 1 = 1 →
      (∀ a ∈ Icc (0 : ℝ) 1, (C.map f).run (χ a) = f (C.run a)) → ∀ s ∈ Ioo (0 : ℝ) 1,
      (C.map f).part (χ s) 1 = (C.part s 1).map f := by
    intro C χ hχm hχc hχ1 hχ s hs
    have hsub : Icc s 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hs.1.le
    have h2 := IGBlueprint.Lib.N47_2Fin.part_of (d := C.map f) (G := fun a => f (C.run a)) (σ := χ) (a := s) (b := 1)
      hs.2.le (hχc.mono hsub) (hχm.monotoneOn.mono hsub) (fun t ht => hχ t (hsub ht))
    rw [hχ1] at h2
    rw [h2]
    have hcont : ContinuousOn (fun u => C.run (s + (1 - s) * u)) unitInterval :=
      ((run_cont C).comp (by fun_prop)).continuousOn
    have e : C.part s 1 = Curve.ofFun (fun u => C.run (s + (1 - s) * u)) := rfl
    rw [e, IGBlueprint.Lib.N77_4Narrow.map_ofFun hcont hf.continuousOn]
    rfl
  have hA' := key A Φ hm hc h1 hΦ p hp
  have hB' := key B Ψ hm' hc' h1' hΨ q hq
  refine ⟨(Φ p, Ψ q), ⟨map_mem hm h0 h1 hp, map_mem hm' h0' h1' hq, ?_⟩, fun b hb => ?_⟩
  · show (A.map f).part (Φ p) 1 = (B.map f).part (Ψ q) 1
    rw [hA', hB', he]
  have hpI : p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.trans (map_mem hm h0 h1 hp).2.le⟩
  obtain ⟨a, ha, rfl⟩ := map_surj hc h0 h1 hbI
  have hap : a ≤ p := (hm.le_iff_le ha hpI).1 hb.2
  rw [hΦ a ha]
  exact mem_image_of_mem _ (hU a ⟨ha.1, hap⟩)

end MoT.Pf.S18_N5s
