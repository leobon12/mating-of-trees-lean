import IGBlueprint.Lib.N69_3FinJhl
import MoT.S25BRAA
import MoT.S25BRAT

/-!
# 25.Fl2, bridge, part C: the conditional law of the chain

`S25BRA.n25_Fl2_chain`: the beads are independent, so the conditional law given the wedge and all chords is a point mass times the product of the
conditional laws of one bead (`oneBead`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S25BRA

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp MoT.Sk25

/-! ## The conditional law -/

/-- The product of laws as in `OneBead` is as `KernelBySide` asks. -/
theorem kernel_of_beads {γ : ℝ} {z : SeedList} {c : ℕ → Curve} {κ : ℕ → Measure HField} [∀ n, IsProbabilityMeasure (κ n)]
    (h : ∀ n, OneBead (bigK γ) z (c n) (κ n)) {L : Measure (RawChain HField × (ℕ → HField))} [IsProbabilityMeasure L]
    (hL : L.map Prod.snd = Measure.infinitePi κ) : KernelBySide γ z c L := by
  choose s h1 h2 h3 using h
  have hev : ∀ n, Measurable fun q : RawChain HField × (ℕ → HField) => q.2 n := fun n => (measurable_pi_apply n).comp measurable_snd
  have hκ : ∀ n, L.map (fun q => q.2 n) = κ n := fun n => by
    rw [← Measure.infinitePi_map_eval κ n, ← hL, Measure.map_map (measurable_pi_apply n) measurable_snd]
    rfl
  refine ⟨s, ae_all_iff.2 fun n => ae_of_ae_map (hev n).aemeasurable (by rw [hκ n]; exact h1 n), fun n i => ?_, fun m l hl => ?_⟩
  · have h4 := h2 n i
    rw [← hκ n] at h4
    refine ⟨h4.1.comp_measurable (hev n), ?_⟩
    rw [← h4.2, AEMeasurable.map_map_of_aemeasurable h4.1 (hev n).aemeasurable]
    rfl
  -- measurable versions of the fields
  let W : ℕ → ℕ → HField → HField := fun n i => (h2 n i).1.mk _
  have hW : ∀ n i, Measurable (W n i) := fun n i => (h2 n i).1.measurable_mk
  have hWe : ∀ n i, (fun g => (fusedAt (bigK γ) (criticalPair (bigK γ)) g (z i)).unsigned) =ᵐ[κ n] W n i := fun n i => (h2 n i).1.ae_eq_mk
  -- independence in one bead
  have hin : ∀ n, iIndepFun (fun (j : {j : Fin m // (l j).1 = n}) g => W n (l j).2 g) (κ n) := by
    intro n
    let e := Fintype.equivFin {j : Fin m // (l j).1 = n}
    have h5 := h3 n _ (fun a => (l (e.symm a)).2) (by
      intro a b hab
      refine e.symm.injective (Subtype.ext (hl ?_))
      refine Prod.ext ((e.symm a).2.trans (e.symm b).2.symm) ?_
      show (c (l (e.symm a)).1).offCell _ = (c (l (e.symm b)).1).offCell _
      rw [(e.symm a).2, (e.symm b).2]
      exact hab)
    have h6 := (h5.congr fun a => hWe n (l (e.symm a)).2).precomp e.injective
    refine h6.congr fun j => ae_of_all _ fun g => ?_
    show W n (l (e.symm (e j))).2 g = _
    rw [e.symm_apply_apply]
  -- all beads
  have hall : iIndepFun (fun (p : (n : ℕ) × {j : Fin m // (l j).1 = n}) (x : ℕ → HField) => W p.1 (l p.2).2 (x p.1)) (Measure.infinitePi κ) := by
    refine iIndepFun_uncurry (X := fun n (j : {j : Fin m // (l j).1 = n}) (x : ℕ → HField) => W n (l j).2 (x n))
      (fun n j => (hW _ _).comp (measurable_pi_apply n)) ?_ fun n => ?_
    · exact iIndepFun_infinitePi (P := κ) (X := fun n g (j : {j : Fin m // (l j).1 = n}) => W n (l j).2 g)
        fun n => measurable_pi_iff.2 fun j => hW _ _
    · refine indep_map (T := fun x : ℕ → HField => x n) (measurable_pi_apply n) (fun j => (hW _ _).aemeasurable) ?_
      rw [Measure.infinitePi_map_eval]; exact hin n
  have h7 := hall.precomp (g := fun j : Fin m => (⟨(l j).1, ⟨j, rfl⟩⟩ : (n : ℕ) × {j : Fin m // (l j).1 = n})) (by
    intro a b hab
    have h8 : (l a).1 = (l b).1 := congrArg Sigma.fst hab
    have h9 := congrArg (fun p : (n : ℕ) × {j : Fin m // (l j).1 = n} => (p.2 : Fin m)) hab
    exact h9)
  have h10 : iIndepFun (fun (j : Fin m) (x : ℕ → HField) => W (l j).1 (l j).2 (x (l j).1)) (L.map Prod.snd) := by rw [hL]; exact h7
  have h12 : iIndepFun (fun (j : Fin m) (q : RawChain HField × (ℕ → HField)) => W (l j).1 (l j).2 (q.2 (l j).1)) L :=
    indep_map (f := fun (j : Fin m) (x : ℕ → HField) => W (l j).1 (l j).2 (x (l j).1)) measurable_snd
      (fun j => ((hW (l j).1 (l j).2).comp (measurable_pi_apply (l j).1)).aemeasurable) h10
  refine h12.congr fun j => ?_
  have h11 : ∀ᵐ g ∂L.map (fun q => q.2 (l j).1), (fusedAt (bigK γ) (criticalPair (bigK γ)) g (z (l j).2)).unsigned = W (l j).1 (l j).2 g := by
    rw [hκ]; exact hWe _ _
  exact (ae_of_ae_map (hev _).aemeasurable h11).mono fun q hq => hq.symm

/-- **25.Fl2, the conditional law** given the wedge and all chords. -/
theorem n25_Fl2_chain : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) (z : SeedList) (hz : inHalf z),
    Conditional (modelLaw γ) (fun q => (q.1, modelChords γ q)) id (fun c L => KernelBySide γ z c.2 L) := by
  intro γ hγ z hz
  have hK := narrow_bigK hγ
  have h0 : 0 < bigK γ := by linarith [hK.1]
  have hΓ : Measurable (graphPath (bigK γ) (criticalPair (bigK γ))) :=
    (N15_6.fieldGraph_graphPath h0 (N6_3.ordered_adjacent _ _)).1
  obtain ⟨κ₀, hG, hR⟩ := oneBead (bigK γ) hK z hz
  let P : Measure (ℕ → HField) := Measure.infinitePi fun _ : ℕ => noise γ
  have hev : ∀ n : ℕ, P.map (fun x => x n) = noise γ := fun n => Measure.infinitePi_map_eval (fun _ : ℕ => noise γ) n
  have hmap : ∀ n : ℕ, P.map (fun x => graphPath (bigK γ) (criticalPair (bigK γ)) (x n)) =
      (noise γ).map (graphPath (bigK γ) (criticalPair (bigK γ))) := fun n => by
    rw [← hev n, Measure.map_map hΓ (measurable_pi_apply n)]; rfl
  have hGn : ∀ n : ℕ, Given P (fun x => graphPath (bigK γ) (criticalPair (bigK γ)) (x n)) (fun x => x n) κ₀ := fun n =>
    N69_3Fin.given_back (measurable_pi_apply n).aemeasurable (hev n) hG
  obtain ⟨κ, hκ, hκe, hGiv⟩ := N5_3.given_independent_coordinates (P := P)
    (U := fun (n : ℕ) x => graphPath (bigK γ) (criticalPair (bigK γ)) (x n)) (V := fun (n : ℕ) x => x n)
    (fun n => hΓ.comp (measurable_pi_apply n)) (fun n => measurable_pi_apply n)
    (iIndepFun_infinitePi (P := fun _ : ℕ => noise γ) (X := fun _ g => (graphPath (bigK γ) (criticalPair (bigK γ)) g, g))
      fun _ => hΓ.prodMk measurable_id) (K := fun _ => κ₀) hGn
  have hU : Measurable fun (x : ℕ → HField) n => graphPath (bigK γ) (criticalPair (bigK γ)) (x n) :=
    measurable_pi_iff.2 fun n => hΓ.comp (measurable_pi_apply n)
  let C : Kernel (ℕ → Curve) (ℕ → HField) := N5_3.coordinateKernel κ
  have hC : ∀ x, C x = Measure.infinitePi fun n => κ n (x n) := fun _ => rfl
  have : IsMarkovKernel C := ⟨fun x => by rw [hC]; infer_instance⟩
  have hfin := given_prod (R := rawWedge γ (midW γ)) (P := P) hU C hGiv
  refine ⟨_, hfin, ?_⟩
  have hgood : ∀ n : ℕ, ∀ᵐ c ∂(modelLaw γ).map (fun q => (q.1, modelChords γ q)), OneBead (bigK γ) z (c.2 n) (κ n (c.2 n)) := by
    intro n
    have h1 : ∀ᵐ c ∂(noise γ).map (graphPath (bigK γ) (criticalPair (bigK γ))), OneBead (bigK γ) z c (κ n c) := by
      have h2 := hκe n
      rw [hmap n] at h2
      filter_upwards [hR, h2] with c a b
      rw [b]; exact a
    have hF : Measurable fun q : RawChain HField × (ℕ → HField) => (q.1, modelChords γ q) :=
      measurable_fst.prodMk (hU.comp measurable_snd)
    have hn : Measurable fun c : RawChain HField × (ℕ → Curve) => c.2 n := (measurable_pi_apply n).comp measurable_snd
    refine ae_of_ae_map (f := fun c : RawChain HField × (ℕ → Curve) => c.2 n) (p := fun c => OneBead (bigK γ) z c (κ n c)) hn.aemeasurable ?_
    have e : ((modelLaw γ).map (fun q => (q.1, modelChords γ q))).map (fun c => c.2 n) =
        (noise γ).map (graphPath (bigK γ) (criticalPair (bigK γ))) := by
      rw [Measure.map_map hn hF, ← hmap n]
      have e1 : (modelLaw γ).map Prod.snd = P := by
        unfold modelLaw; rw [Measure.map_snd_prod, measure_univ, one_smul]
      have h2 : Measurable fun x : ℕ → HField => graphPath (bigK γ) (criticalPair (bigK γ)) (x n) := hΓ.comp (measurable_pi_apply n)
      rw [← e1, Measure.map_map h2 measurable_snd]
      rfl
    rw [e]; exact h1
  filter_upwards [ae_all_iff.2 hgood] with c hc
  refine kernel_of_beads (κ := fun n => κ n (c.2 n)) hc ?_
  rw [Measure.map_snd_prod, measure_univ, one_smul, hC]

end MoT.S25BRA
