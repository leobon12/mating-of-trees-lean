/-
The walks from the first visits of the plane curve: they pass through every point at countably many times, lie in the cut at
that time, and the time is the only visit of its point.
-/
import MoT.Pf.S18_N5sd
import MoT.Pf.S18_N6c
import MoT.Pf.S18_N8b

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical Topology

namespace MoT.Pf.S18_N5s

lemma thin_of_loc {A : Curve} (h : MoT.Pf.S18_N8.Loc A) : Thin A := by
  intro x
  set s := {a ∈ Ioo (0 : ℝ) 1 | A.run a = x} with hs
  choose! d hd hinj using h
  have hnb : ∀ a ∈ s, Icc (a - d a) (a + d a) ∈ 𝓝[s] a := fun a ha =>
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by have := hd a ha.1; linarith) (by have := hd a ha.1; linarith))
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hnb
  refine htc.mono fun a ha => ?_
  obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hcov ha)
  have hbs := hts hb
  have hbd := hd b hbs.1
  have : a = b := hinj b hbs.1 hab ⟨by linarith, by linarith⟩ (by rw [ha.2, hbs.2])
  rwa [this]

lemma translate_continuous (w : ℂ) : Continuous (IGBlueprint.translate w) := IGBlueprint.Lib.N34_5Fin.continuous_translate' w

lemma translate_injective (w : ℂ) : Function.Injective (IGBlueprint.translate w) :=
  Option.map_injective (add_left_injective w)

lemma ae_mem_md {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ c ∂curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md :=
  MoT.Pf.S17_N17_2.ae_md (flowing_sq hγ)

/-- **The walks from a first visit are thin.** -/
theorem thin_mark (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (w : ℂ) :
    ∀ᵐ c ∂curveLaw γ, ∀ i, Thin (walk (γ ^ 2) c (c.through w) i) := by
  filter_upwards [MoT.Pf.S18_N8.ae_calm_mark hγ w, ae_mem_md hγ] with c h hc i
  rw [MoT.Pf.S18_N6.walk_mark hc]
  exact thin_map (thin_of_loc (h i)) (translate_continuous w) (translate_injective w)

lemma through_zero_of_md {c : Contour} (hc : c ∈ MoT.Pf.S17_N17_2.Md) : c.through 0 = 0 := by
  have h := hc.1.2.2
  have h1 := hc.1.1
  simp only [IGBlueprint.Lib.N32_3Fin.fst, ite_eq_left h1] at h
  exact h

/-- **The root walks are thin.** -/
theorem thin_root (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂curveLaw γ, ∀ i, Thin (walk (γ ^ 2) c 0 i) := by
  filter_upwards [thin_mark γ hγ 0, ae_mem_md hγ] with c h hc i
  have := h i
  rwa [through_zero_of_md hc] at this

/-- **The walks from a first visit lie in the cut at that time, and the time is the only visit of its point.** -/
theorem cut_single_mark (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (w : ℂ) :
    ∀ᵐ c ∂curveLaw γ, CutAt γ c (c.through w) ∧ SingleAt c (c.through w) := by
  filter_upwards [MoT.Pf.S18_N6.marks_good γ hγ (fun _ => w)] with c h
  have hm : c.through w ∈ range (fun _ : ℕ => c.through w) := ⟨0, rfl⟩
  refine ⟨fun i => ?_, h.single _ hm⟩
  rw [h.frontier _ hm]
  cases i
  · exact subset_union_left
  · exact subset_union_right

end MoT.Pf.S18_N5s
