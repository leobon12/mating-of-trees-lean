import IGBlueprint.Lib.N13_1FinPull
import IGBlueprint.Lib.N50_2FinYSim
import IGBlueprint.Lib.N60_1FinNst
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N72_2FinFrh
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S36Jordan
import IGBlueprint.S76WeldingData
import MoT.Pf.S19_N1w
import MoT.Pf.S19_N1p

/-!
# The banks of the pieces at one quantum time

19.N19.1 (`S19_N1c`, `S19_N1o`, `S19_N1p`, `S19_N1w`) is written for the time `0`. Its proofs from the walks to the lengths
use the time only through the walks and the half of the curve at this time, so they are given here for one field, one curve
and any time `T` at which the walks are good.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint OnePoint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S21_H2so

open Metric

local notation "QH" => QuantumZipper.H

open MoT MoT.Sfc MoT.Anc MoT.S19 MoT.Pf.S19_N1 MoT.Pf.S19_N1o MoT.Pf.S19_N1p

/-- The field and the two walks at the time `T`. -/
def wallsAt (γ : ℝ) (H : PlaneField) (η : Contour) (T : ℝ) : Dec ⊤ 2 :=
  (H, ![walk (γ ^ 2) η T .left, walk (γ ^ 2) η T .right])

/-- The components of the two halves at the time `T` are the pieces between the walls. -/
def PiecesAt (γ : ℝ) (η : Contour) (T : ℝ) : Prop :=
  ∀ e : Side, ∀ U, IsComp (onSphere (win (halfImage η T e))) U ↔
    ∃ p, IsPiece planeRegion (fun s => walk (γ ^ 2) η T (e.select s.opp s)) p ∧ p.U = U

/-- In each half at the time `T`, two components whose pieces begin in one order on one wall begin in the same order on
the other (the statement of 19.N19.1 on the order of the pieces). -/
def SameOrderAt (γ : ℝ) (η : Contour) (T : ℝ) : Prop :=
  ∀ (e : Side) (p p' : Piece), IsPiece planeRegion (fun s => walk (γ ^ 2) η T (e.select s.opp s)) p →
    IsPiece planeRegion (fun s => walk (γ ^ 2) η T (e.select s.opp s)) p' →
    IsComp (onSphere (win (halfImage η T e))) p.U → IsComp (onSphere (win (halfImage η T e))) p'.U →
    p.U ≠ p'.U → p.a .left < p'.a .left → p.a .right < p'.a .right

lemma halfWalls_wallsAt (γ : ℝ) (H : PlaneField) (η : Contour) (T : ℝ) (e : Side) :
    halfWalls e (wallsAt γ H η T).2 = fun s => walk (γ ^ 2) η T (e.select s.opp s) := by
  funext s
  cases e <;> cases s <;> rfl

variable (γ : ℝ) (H : PlaneField) (η : Contour) (T : ℝ)

/-! ### Two facts of 19.N19.1 at the time `T`, by shifting the clock -/

lemma halfImage_shift (c : Contour) (T : ℝ) (e : Side) :
    halfImage (retime c (· + T)) 0 e = halfImage c T e := by
  cases e
  · show (c.η ∘ (· + T)) '' Iic 0 = c.η '' Iic T
    rw [image_comp, image_add_const_Iic, zero_add]
  · show (c.η ∘ (· + T)) '' Ici 0 = c.η '' Ici T
    rw [image_comp, image_add_const_Ici, zero_add]

lemma measureTime_shift {μ : Measure ℂ} {c : Contour} (hm : MeasureTime μ c) (T : ℝ) :
    MeasureTime μ (retime c (· + T)) := by
  intro s t hst
  have h1 : (retime c (· + T)).interval s t = c.interval (s + T) (t + T) := by
    show (c.η ∘ (· + T)) '' Icc s t = c.η '' Icc (s + T) (t + T)
    rw [image_comp, image_add_const_Icc]
  rw [h1, hm _ _ (by linarith), add_sub_add_right_eq_sub]

lemma disjoint_interior_at {μ : Measure ℂ} {c : Contour} (hm : MeasureTime μ c) (hc : Continuous c.η) (T : ℝ)
    (e : Side) : Disjoint (interior (halfImage c T e)) (halfImage c T e.opp) := by
  have h := disjoint_interior_past (c := retime c (· + T)) (measureTime_shift hm T)
    (hc.comp (continuous_add_const T)) e
  rwa [halfImage_shift, halfImage_shift] at h

lemma existsUnique_half_at {μ : Measure ℂ} {c : Contour} (hm : MeasureTime μ c) (hp : c.proper)
    (hs : Function.Surjective c.η) (T : ℝ) {U : Set Sph} (hU : IsComp (pt '' (MoT.Sfc.cut c T)ᶜ) U) :
    ∃! e : Side, IsComp (onSphere (win (halfImage c T e))) U := by
  have hp' : (retime c (· + T)).proper :=
    ⟨hp.1.comp (continuous_add_const T), hp.2.1.comp (tendsto_atBot_add_const_right atBot T tendsto_id),
      hp.2.2.comp (tendsto_atTop_add_const_right atTop T tendsto_id)⟩
  have hs' : Function.Surjective (retime c (· + T)).η := hs.comp (Homeomorph.addRight T).surjective
  have hcut : MoT.Sfc.cut (retime c (· + T)) 0 = MoT.Sfc.cut c T := by
    show halfImage (retime c (· + T)) 0 .left ∩ halfImage (retime c (· + T)) 0 .right = _
    rw [halfImage_shift, halfImage_shift]
    rfl
  obtain ⟨e, he, hu⟩ := existsUnique_half (measureTime_shift hm T) hp' hs' (U := U) (by rwa [hcut])
  refine ⟨e, ?_, fun e' he' => hu e' ?_⟩
  · rwa [halfImage_shift] at he
  · show IsComp (onSphere (win (halfImage (retime c (· + T)) 0 e'))) U
    rwa [halfImage_shift]

lemma separated_walks_at {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} {T₀ : ℝ} (hG : GoodWalks γ h c S)
    (h0 : T₀ ∈ S) (σ : Side → Side) (hσ : ∀ s, σ s.opp = (σ s).opp) :
    Separated (fun s => walk (γ ^ 2) c T₀ (σ s)) := by
  have key : ∀ (i : Side) (a b : ℝ), a < b → 0 ≤ a → b ≤ 1 → ∀ T : Set ℝ,
      wallLen γ h (walk (γ ^ 2) c T₀ i) T = 0 → ¬ Ioo a b ⊆ T := by
    intro i a b hab ha hb T hT hsub
    have hpos := (hG.common T₀ h0 i).2.2.1 a b ha hab hb
    exact hpos.ne' (measure_mono_null hsub hT)
  refine ⟨fun s a b ha hab hb H => ?_, fun s a b ha hab hb H => ?_⟩
  · refine key (σ s) a b hab ha hb _ (hG.simple T₀ h0 (σ s)) fun t ht => ?_
    exact ⟨⟨ha.trans ht.1.le, ht.2.le.trans hb⟩, H t ht⟩
  · refine key (σ s) a b hab ha hb _ (hG.other T₀ h0 T₀ h0 (σ s)) fun t ht => ?_
    refine ⟨⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩, ?_⟩
    have := H t ht
    rwa [hσ] at this

/-- The time intervals of the pieces carry all the length of each wall. -/
theorem fullLength_at {S : Set ℝ} (h0 : T ∈ S) (hG : GoodWalks γ H η S) (hm : MeasureTime (planeArea γ H) η)
    (hp : η.proper) (hs : Function.Surjective η.η) (hP : PiecesAt γ η T)
    (hr : ∀ e : Side, halfImage η T e = closure (interior (halfImage η T e)))
    (hl : ∀ i : Side, ∀ a ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ InjOn (walk (γ ^ 2) η T i).run (Icc (a - d) (a + d)))
    (e : Side) (d : CutData) (hd : IsHalfCut γ (wallsAt γ H η T) e d) (s : Side) :
    wallLen γ H (halfWalls e (wallsAt γ H η T).2 s)
      (⋃ m ∈ {m | (d.out m).isSome}, Ioo ((d.piece m).a s) ((d.piece m).b s))ᶜ = 0 := by
  set q := wallsAt γ H η T with hq

  set A : Side → Curve := halfWalls e q.2 with hAdef
  have hAw : A = fun s => walk (γ ^ 2) η T (e.select s.opp s) := by
    funext s
    rw [hAdef]
    cases e <;> cases s <;> rfl
  set i := e.select s.opp s with hi
  set C := walk (γ ^ 2) η T i with hC
  set B := walk (γ ^ 2) η T i.opp with hB
  have hAs : A s = C := by rw [hAw]
  have hAo : A s.opp = B := by
    rw [hAw, hB, hi]
    cases e <;> cases s <;> rfl
  have hpole : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, (walk (γ ^ 2) η T j).run t ≠ pole := by
    intro j t ht hc
    have hends := (hG.ends T h0 j).2.2
    have : t ∈ (walk (γ ^ 2) η T j).times pole := ⟨Ioo_subset_Icc_self ht, hc⟩
    rw [hends] at this
    exact ht.2.ne this
  have hν1 : wallLen γ H C (Ioo 0 1)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (seen_subset _ _)) ((hG.common T h0 i).1 .left).1
  have hν2 := hG.simple T h0 i
  have hν3 := hG.other T h0 T h0 i
  show wallLen γ H (A s) (⋃ m ∈ {m | (d.out m).isSome}, Ioo ((d.piece m).a s) ((d.piece m).b s))ᶜ = 0
  rw [hAs]
  refine measure_mono_null (t := (Ioo (0 : ℝ) 1)ᶜ ∪ {a ∈ unitInterval | C.run a ∈ C.multiple} ∪
    {a ∈ Ioo (0 : ℝ) 1 | C.run a ∈ B.trace}) ?_ (measure_union_null (measure_union_null hν1 hν2) hν3)
  intro t ht
  by_contra hc
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := by
    by_contra h'
    exact hc (Or.inl (Or.inl h'))
  have htI : t ∈ unitInterval := Ioo_subset_Icc_self ht01
  have honce : ∀ u ∈ unitInterval, C.run u = C.run t → u = t := by
    intro u hu e'
    by_contra hne
    exact hc (Or.inl (Or.inr ⟨htI, Set.one_lt_encard_iff.2 ⟨u, t, ⟨hu, e'⟩, ⟨htI, rfl⟩, hne⟩⟩))
  have hoff : C.run t ∉ B.trace := fun h' => hc (Or.inr ⟨ht01, h'⟩)
  refine ht ?_
  set z : ℂ := value (C.run t) with hz
  have hzt : pt z = C.run t := pt_value (hpole i t ht01)
  -- an arc of the wall around `t` and a disk which meets nothing else of the two walls
  obtain ⟨dt, hdt, hinj⟩ := hl i t ht01
  set c := max (t - dt) (t / 2) with hcdef
  set d' := min (t + dt) ((t + 1) / 2) with hddef
  have hc0 : 0 < c := lt_max_of_lt_right (by linarith [ht01.1])
  have hct : c < t := max_lt (by linarith) (by linarith [ht01.1])
  have htd : t < d' := lt_min (by linarith) (by linarith [ht01.2])
  have hd1 : d' < 1 := min_lt_of_right_lt (by linarith [ht01.2])
  have hcd : Icc c d' ⊆ Icc (t - dt) (t + dt) := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hI01 : Icc c d' ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨hc0.trans_le hu.1, hu.2.trans_lt hd1⟩
  set g : ℝ → ℂ := fun u => value (C.run u) with hgdef
  have hgc : ContinuousOn g (Icc c d') := fun u hu =>
    (continuousAt_value (hpole i u (hI01 hu))).comp_continuousWithinAt
      ((continuousOn_run C u (Ioo_subset_Icc_self (hI01 hu))).mono
        fun v hv => Ioo_subset_Icc_self (hI01 hv))
  have hptg : ∀ u ∈ Icc c d', pt (g u) = C.run u := fun u hu => pt_value (hpole i u (hI01 hu))
  have hgi : InjOn g (Icc c d') := by
    intro u hu v hv e'
    refine hinj (hcd hu) (hcd hv) ?_
    rw [← hptg u hu, ← hptg v hv, e']
  set K : Set Sph := C.run '' (Icc 0 c ∪ Icc d' 1) ∪ B.trace with hK
  have hKI : Icc 0 c ∪ Icc d' 1 ⊆ unitInterval :=
    union_subset (Icc_subset_Icc le_rfl (by linarith [ht01.2]))
      (Icc_subset_Icc (by linarith [ht01.1]) le_rfl)
  have hKc : IsClosed K :=
    (((isCompact_Icc.union isCompact_Icc).image_of_continuousOn ((continuousOn_run C).mono hKI)).union
      (isCompact_Icc.image_of_continuousOn (continuousOn_run B))).isClosed
  have hzK : pt z ∉ K := by
    rw [hzt]
    rintro (⟨u, hu, e'⟩ | h')
    · have := honce u (hKI hu) e'
      rcases hu with h' | h'
      exacts [absurd (this ▸ h'.2) (not_le.2 hct), absurd (this ▸ h'.1) (not_le.2 htd)]
    · exact hoff h'
  obtain ⟨R, hR, hRK⟩ := Metric.isOpen_iff.1 (hKc.isOpen_compl.preimage OnePoint.continuous_coe) z hzK
  obtain ⟨δ, hδ, W1, W2, p1, p2, s1, s2, hcov⟩ := two_sides hgc hgi ⟨hct, htd⟩ hR
  have hgt : g t = z := rfl
  rw [hgt] at s1 s2 hcov
  -- the two walls and the half
  have hcut : ∀ y : ℂ, y ∈ MoT.Sfc.cut η T ↔ pt y ∈ (walk (γ ^ 2) η T .left).trace ∨
      pt y ∈ (walk (γ ^ 2) η T .right).trace := by
    intro y
    rw [hG.frontier T h0]
    rfl
  have hcutC : ∀ y : ℂ, pt y ∈ C.trace → y ∈ MoT.Sfc.cut η T := by
    intro y hy
    rw [hcut]
    rw [hC] at hy
    cases hi' : i
    · rw [hi'] at hy; exact Or.inl hy
    · rw [hi'] at hy; exact Or.inr hy
  have hcutCB : ∀ y : ℂ, y ∈ MoT.Sfc.cut η T → pt y ∈ C.trace ∨ pt y ∈ B.trace := by
    intro y hy
    rw [hcut] at hy
    rw [hC, hB]
    cases i
    exacts [hy, hy.symm]
  have hzcut : z ∈ MoT.Sfc.cut η T := hcutC z ⟨t, htI, hzt.symm⟩
  have hzhalf : z ∈ halfImage η T e := by
    cases e
    exacts [hzcut.1, hzcut.2]
  have hint : interior (halfImage η T e) ⊆ (MoT.Sfc.cut η T)ᶜ := by
    intro y hy hyc
    refine disjoint_left.1 (disjoint_interior_at hm hp.1 T e) hy ?_
    cases e
    exacts [hyc.2, hyc.1]
  have hzcl : z ∈ closure (ball z δ ∩ interior (halfImage η T e)) :=
    isOpen_ball.inter_closure ⟨mem_ball_self hδ, (hr e).subset hzhalf⟩
  have hsub : ball z δ ∩ interior (halfImage η T e) ⊆
      W1 ∩ interior (halfImage η T e) ∪ W2 ∩ interior (halfImage η T e) := by
    rintro y ⟨hy, hyi⟩
    have hyg : y ∉ g '' Icc c d' := by
      rintro ⟨u, hu, e'⟩
      exact hint hyi (hcutC y ⟨u, Ioo_subset_Icc_self (hI01 hu), by rw [← e', hptg u hu]⟩)
    rcases hcov ⟨hy, hyg⟩ with h' | h'
    exacts [Or.inl ⟨h', hyi⟩, Or.inr ⟨h', hyi⟩]
  obtain ⟨W, hWp, hWs, hzW⟩ : ∃ W : Set ℂ, IsPreconnected W ∧ W ⊆ ball z R \ g '' Icc c d' ∧
      z ∈ closure (W ∩ interior (halfImage η T e)) := by
    have h' := closure_mono hsub hzcl
    rw [closure_union] at h'
    rcases h' with h' | h'
    exacts [⟨W1, p1, s1, h'⟩, ⟨W2, p2, s2, h'⟩]
  obtain ⟨y, hyW, hyi⟩ := closure_nonempty_iff.1 ⟨z, hzW⟩
  have hWcut : W ⊆ (MoT.Sfc.cut η T)ᶜ := by
    intro y' hy' hyc
    have hyK : pt y' ∉ K := hRK (hWs hy').1
    rcases hcutCB y' hyc with h' | h'
    swap
    · exact hyK (Or.inr h')
    obtain ⟨u, hu, e'⟩ := h'
    by_cases hcase : u ∈ Icc c d'
    · refine (hWs hy').2 ⟨u, hcase, ?_⟩
      show value (C.run u) = y'
      rw [e']
      rfl
    · refine hyK (Or.inl ⟨u, ?_, e'⟩)
      rcases le_total u c with h1 | h1
      · exact Or.inl ⟨hu.1, h1⟩
      rcases le_total d' u with h2 | h2
      · exact Or.inr ⟨h2, hu.2⟩
      exact (hcase ⟨h1, h2⟩).elim
  -- the component of the complement of the walls which contains this side
  set V := connectedComponentIn (MoT.Sfc.cut η T)ᶜ y with hV
  have hyc : y ∈ (MoT.Sfc.cut η T)ᶜ := hWcut hyW
  have hWV : W ⊆ V := hWp.subset_connectedComponentIn hyW hWcut
  have hyV : y ∈ V := mem_connectedComponentIn hyc
  have hVc : IsComp (pt '' (MoT.Sfc.cut η T)ᶜ) (pt '' V) := isComp_image_pt.2 ⟨y, hyc, rfl⟩
  obtain ⟨e', he', -⟩ := existsUnique_half_at hm hp hs T hVc
  have hee : e' = e := by
    have h1 : IsComp (interior (halfImage η T e')) V := isComp_image_pt.1 he'
    obtain ⟨w, -, hVw⟩ := h1
    have hyi' : y ∈ interior (halfImage η T e') := by
      rw [hVw] at hyV
      exact connectedComponentIn_subset _ _ hyV
    by_contra hne
    have hopp : e' = e.opp := by
      cases e' <;> cases e
      exacts [(hne rfl).elim, rfl, rfl, (hne rfl).elim]
    rw [hopp] at hyi'
    exact disjoint_left.1 (disjoint_interior_at hm hp.1 T e) hyi (interior_subset hyi')
  rw [hee] at he'
  obtain ⟨p, hpp, hpU⟩ := (hP e _).1 he'
  have hbead : ∀ k, (d.out k).isSome → IsPiece planeRegion A (d.piece k) := by
    intro k hk
    obtain ⟨⟨l, g'⟩, hg'⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨l', h', c', hr', hp', -⟩ := hd.1 k l g' hg'
    unfold RawChain.single at hr'
    split_ifs at hr' with h1
    have hq : (h', c') = q := (Prod.mk.inj (Option.some.inj hr')).2.symm
    have hc' : c' = q.2 := congrArg Prod.snd hq
    subst hc'
    exact hp'
  obtain ⟨m, hmo, -, hmU⟩ := hd.2.2.1 0 0 q.1 q.2 (by simp [RawChain.single]) p
    (by rw [show halfWalls e q.2 = _ from halfWalls_wallsAt γ H η T e]; exact hpp)
  refine mem_iUnion₂.2 ⟨m, hmo, ?_⟩
  have hPm := hbead m hmo
  set P' := d.piece m with hP'
  -- the point is on the boundary of the piece, hence on the bank of the wall
  have hzU : pt z ∈ closure P'.U := by
    rw [hmU, hpU]
    refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ ?_)
    exact closure_mono (inter_subset_left.trans hWV) hzW
  have hUsub : P'.U ⊆ planeRegion \ ((A .left).trace ∪ (A .right).trace) := by
    obtain ⟨w, -, hw⟩ := hPm.1
    rw [hw]
    exact connectedComponentIn_subset _ _
  have hUoff : ∀ w ∈ P'.U, ∀ j : Side, w ∉ (A j).trace := by
    intro w hw j hj
    refine (hUsub hw).2 ?_
    cases j
    exacts [Or.inl hj, Or.inr hj]
  have hzB : pt z ∉ B.trace := fun h' => hzK (Or.inr h')
  have hF := (hPm.2 s).1
  have hbij : BijOn P'.F half P'.U := hF.1.1.2.2.1
  have hcont : ContinuousOn P'.F (closure half) := hF.1.2
  have himg : closure P'.U ⊆ P'.F '' closure half := by
    have hcpt : IsCompact (P'.F '' closure half) := isClosed_closure.isCompact.image_of_continuousOn hcont
    exact closure_minimal (hbij.image_eq ▸ image_mono subset_closure) hcpt.isClosed
  obtain ⟨w, hw, hFw⟩ := himg hzU
  have hbmem : ∀ j : Side, P'.b j ∈ unitInterval := by
    intro j
    obtain ⟨ha, hab, hb, -⟩ := (hPm.2 j).2
    exact ⟨(ha.trans_lt hab).le, hb⟩
  by_cases hwp : w = pole
  · refine (hzB ?_).elim
    rw [← hFw, hwp, ((hPm.2 s.opp).1).2.2, hAo]
    exact ⟨_, hbmem _, rfl⟩
  obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hwp
  have hvcl : v ∈ closure QH := by
    have h1 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image QH
    rw [h1]
    exact hw
  have hvim : 0 ≤ v.im := by
    have : QH = {z : ℂ | (0 : ℝ) < z.im} := rfl
    rwa [this, Complex.closure_setOfPred_lt_im] at hvcl
  rcases hvim.lt_or_eq with him | him
  · have h1 : P'.F (pt v) ∈ P'.U := hbij.mapsTo (mem_image_of_mem pt (show v ∈ QH from him))
    change P'.F (pt v) = pt z at hFw
    rw [hFw] at h1
    have h2 := hUoff _ h1 s
    rw [hAs] at h2
    exact (h2 ⟨t, htI, hzt.symm⟩).elim
  have hvr : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [← him])
  change P'.F (pt v) = pt z at hFw
  rw [hvr] at hFw
  set y0 := v.re with hy0
  rcases lt_trichotomy y0 0 with hneg | hzero | hpos
  on_goal 2 =>
    refine (hzB ?_).elim
    have h1 := ((hPm.2 s.opp).1).2.1
    rw [hzero, Complex.ofReal_zero] at hFw
    rw [← hFw, h1, hAo]
    obtain ⟨ha, hab, hb, -⟩ := (hPm.2 s.opp).2
    exact ⟨_, ⟨ha, (hab.trans_le hb).le⟩, rfl⟩
  all_goals
    obtain ⟨j, v', hv', e'⟩ : ∃ j : Side, ∃ v' > 0, j.sign * v' = y0 := by
      first
        | exact ⟨.left, -y0, neg_pos.2 ‹y0 < 0›, by simp [Side.sign]⟩
        | exact ⟨.right, y0, ‹0 < y0›, by simp [Side.sign]⟩
    obtain ⟨-, -, -, -, -, hum, hrun⟩ := (hPm.2 j).2
    have h1 := hrun v' hv'
    rw [e'] at h1
    change P'.F (pt (y0 : ℂ)) = _ at h1
    rw [hFw] at h1
    have humem : P'.u j v' ∈ Ioo (P'.a j) (P'.b j) := hum ▸ mem_image_of_mem _ hv'
    have huI : P'.u j v' ∈ unitInterval := by
      obtain ⟨ha, -, hb, -⟩ := (hPm.2 j).2
      exact ⟨ha.trans humem.1.le, humem.2.le.trans hb⟩
    have hjs : j = s := by
      by_contra hne
      have hj : j = s.opp := by
        cases j <;> cases s
        exacts [(hne rfl).elim, rfl, rfl, (hne rfl).elim]
      refine hzB ?_
      rw [h1, hj, hAo]
      exact ⟨_, hj ▸ huI, rfl⟩
    subst hjs
    rw [hAs, hzt] at h1
    rwa [honce _ huI h1.symm] at humem

/-- The pieces come in the order of the labels on each wall. -/
theorem order_at {S : Set ℝ} (h0 : T ∈ S) (hG : GoodWalks γ H η S) (hP : PiecesAt γ η T) (hco : SameOrderAt γ η T)
    (e : Side) (d : CutData) (hd : IsHalfCut γ (wallsAt γ H η T) e d) (s : Side)
    (hF : ∀ e : Side, ∀ d, IsHalfCut γ (wallsAt γ H η T) e d → ∀ s : Side,
      wallLen γ H (halfWalls e (wallsAt γ H η T).2 s)
        (⋃ m ∈ {m | (d.out m).isSome}, Ioo ((d.piece m).a s) ((d.piece m).b s))ᶜ = 0) :
    (∀ m m', (d.out m).isSome → (d.out m').isSome → m ≠ m' →
      (lab d.out m < lab d.out m' ∧ (d.piece m).b s ≤ (d.piece m').a s) ∨
      (lab d.out m' < lab d.out m ∧ (d.piece m').b s ≤ (d.piece m).a s)) ∧
    wallLen γ H (halfWalls e (wallsAt γ H η T).2 s)
      (⋃ m ∈ {m | (d.out m).isSome}, Ioo ((d.piece m).a s) ((d.piece m).b s))ᶜ = 0 := by
  have hS : ∀ e : Side, ∀ d, IsHalfCut γ (wallsAt γ H η T) e d → ∀ m m', (d.out m).isSome → (d.out m').isSome →
      (d.piece m).a .left < (d.piece m').a .left → (d.piece m).a .right < (d.piece m').a .right := by
    intro e d hd m m' hm hm' hlt
    have hbead : ∀ k, (d.out k).isSome → IsPiece planeRegion (halfWalls e (wallsAt γ H η T).2) (d.piece k) := by
      intro k hk
      obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hk
      obtain ⟨l', h', c', hr, hp, -⟩ := hd.1 k l g hg
      unfold RawChain.single at hr
      split_ifs at hr with h1
      have hq : (h', c') = wallsAt γ H η T := (Prod.mk.inj (Option.some.inj hr)).2.symm
      have hc' : c' = (wallsAt γ H η T).2 := congrArg Prod.snd hq
      subst hc'
      exact hp
    have hU : (d.piece m).U ≠ (d.piece m').U := fun e' => by
      have hi : ∀ k, (d.out k).isSome → d.idx k = 0 := by
        intro k hk
        obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hk
        obtain ⟨l', h', c', hr, -, -⟩ := hd.1 k l g hg
        unfold RawChain.single at hr
        split_ifs at hr with h1
        exact h1
      have := hd.2.1 m m' hm hm' ((hi m hm).trans (hi m' hm').symm) e'
      subst this
      exact lt_irrefl _ hlt
    have hw := halfWalls_wallsAt γ H η T e
    exact hco e _ _ (hw ▸ hbead m hm) (hw ▸ hbead m' hm')
      ((hP e _).2 ⟨_, hw ▸ hbead m hm, rfl⟩) ((hP e _).2 ⟨_, hw ▸ hbead m' hm', rfl⟩) hU hlt
  refine ⟨fun m m' hm hm' hmm => ?_, hF e d hd s⟩
  set q := wallsAt γ H η T with hq

  set A : Side → Curve := halfWalls e q.2 with hAdef
  have hAw : A = fun s => walk (γ ^ 2) η T (e.select s.opp s) := by
    funext s
    rw [hAdef]
    cases e <;> cases s <;> rfl
  have hsep : Separated A := by
    rw [hAw]
    exact separated_walks_at hG h0 (fun s => e.select s.opp s) fun s => by cases e <;> cases s <;> rfl
  have hpole : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (A s).run t ≠ pole := by
    intro s t ht hc
    have hends := (hG.ends T h0 (e.select s.opp s)).2.2
    have : t ∈ (A s).times pole := ⟨Ioo_subset_Icc_self ht, hc⟩
    rw [hAw] at this
    simp only at this
    rw [hends] at this
    exact ht.2.ne this
  -- the single bead
  have hbead : ∀ k, (d.out k).isSome → d.idx k = 0 ∧ IsPiece planeRegion A (d.piece k) := by
    intro k hk
    obtain ⟨⟨l, g⟩, hg'⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨l', h', c', hr, hp, -⟩ := hd.1 k l g hg'
    unfold RawChain.single at hr
    split_ifs at hr with h1
    have hq : (h', c') = q := (Prod.mk.inj (Option.some.inj hr)).2.symm
    have hc : c' = q.2 := congrArg Prod.snd hq
    subst hc
    exact ⟨h1, hp⟩
  have hU : (d.piece m).U ≠ (d.piece m').U := fun e' =>
    hmm (hd.2.1 m m' hm hm' ((hbead m hm).1.trans (hbead m' hm').1.symm) e')
  have hdis := fun t => disjoint_intervals hsep hpole (hbead m hm).2 (hbead m' hm').2 hU t
  have hne : ∀ k, (d.out k).isSome → ∀ t, (d.piece k).a t < (d.piece k).b t := fun k hk t =>
    ((hbead k hk).2.2 t).2.2.1
  -- the order of two intervals which do not meet
  have sep : ∀ {a b a' b' : ℝ}, a < b → a' < b' → Disjoint (Ioo a b) (Ioo a' b') → a < a' → b ≤ a' := by
    intro a b a' b' _ h2 h3 h4
    rw [Ioo_disjoint_Ioo] at h3
    rcases min_le_iff.1 h3 with h5 | h5 <;> rcases le_max_iff.1 h5 with h6 | h6 <;> linarith
  have hlab : ∀ k k', (d.out k).isSome → (d.out k').isSome → (d.piece k).a .left < (d.piece k').a .left →
      lab d.out k < lab d.out k' ∧ (d.piece k).a s < (d.piece k').a s := by
    intro k k' hk hk' hlt
    refine ⟨(hd.2.2.2 k k' hk hk').2 (Or.inr ⟨(hbead k hk).1.trans (hbead k' hk').1.symm, hlt⟩), ?_⟩
    cases s
    exacts [hlt, hS e d hd k k' hk hk' hlt]
  have hal : (d.piece m).a .left ≠ (d.piece m').a .left := by
    intro e'
    have h1 := hne m hm .left
    have h2 := hne m' hm' .left
    have h3 := hdis .left
    rw [Ioo_disjoint_Ioo, ← e', max_self] at h3
    rw [← e'] at h2
    exact absurd h3 (not_le.2 (lt_min h1 h2))
  rcases lt_or_gt_of_ne hal with hlt | hlt
  · obtain ⟨hl, ha⟩ := hlab m m' hm hm' hlt
    exact Or.inl ⟨hl, sep (hne m hm s) (hne m' hm' s) (hdis s) ha⟩
  · obtain ⟨hl, ha⟩ := hlab m' m hm' hm hlt
    exact Or.inr ⟨hl, sep (hne m' hm' s) (hne m hm s) (hdis s).symm ha⟩

/-- The banks of the pieces are the walls on the intervals of the pieces. -/
theorem shores_at {S : Set ℝ} (h0 : T ∈ S) (hg : GoodWalks γ H η S)
    (he : ∀ (i j : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), ShoreChart (walk (γ ^ 2) η T i) j F J u →
      EdgeRule γ hWin J (chg γ hWin (localCoord F) H))
    (e : Side) (d : CutData) (hd : IsHalfCut γ (wallsAt γ H η T) e d) (m : ℕ) (hm : (d.out m).isSome) (s : Side) :
    (bankLen γ (fieldAt d.out m) s).map ((d.piece m).u s) =
      (wallLen γ H (halfWalls e (wallsAt γ H η T).2 s)).restrict (Ioo ((d.piece m).a s) ((d.piece m).b s)) := by
  set q := wallsAt γ H η T with hqq

  obtain ⟨⟨l', g⟩, hg'⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h', c, hr, hp, hchg⟩ := hd.1 m l' g hg'
  simp only [RawChain.single] at hr
  split_ifs at hr
  have hq : q = (h', c) := congrArg Prod.snd (Option.some.inj hr)
  have h1 : h' = H := (congrArg Prod.fst hq).symm
  have h2 : c = q.2 := (congrArg Prod.snd hq).symm
  rw [h2] at hp
  have hfield : fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) H := by
    simp only [fieldAt, hg', Option.map_some, Option.getD_some]
    rw [hchg, h1]
  rw [hfield]
  have hw : ∀ s : Side, ∃ i, halfWalls e q.2 s = walk (γ ^ 2) η T i := by
    intro s
    have : ∀ i : Side, q.2 (sideOf i) = walk (γ ^ 2) η T i := fun i => by
      cases i <;> rfl
    exact ⟨_, this _⟩
  choose i hi using hw
  have hchart := fun s => (hp.2 s).1
  refine bank_length γ H (halfWalls e q.2) (d.piece m).a (d.piece m).b (d.piece m).u _ _
    hchart (fun s => (hp.2 s).2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
  · intro s z hz hzA
    obtain ⟨w0, -, hU⟩ := hp.1
    rw [hU] at hz
    have hz' := (connectedComponentIn_subset _ _ hz).2
    cases s
    · exact hz' (Or.inl hzA)
    · exact hz' (Or.inr hzA)
  · intro s; rw [hi s]; exact (hg.ends T h0 (i s)).2.1
  · intro s
    rw [hi s, (hg.ends T h0 (i s)).1]
    exact OnePoint.coe_ne_infty _
  · intro s; rw [hi s]; exact hg.simple T h0 (i s)
  · intro s; rw [hi s]; exact (hg.common T h0 (i s)).1
  · intro s; rw [hi s]; exact (hg.common T h0 (i s)).2.2.1
  · intro s; rw [hi s]; exact (hg.common T h0 (i s)).2.2.2.1
  · intro s j G I w hw
    rw [hi s] at hw
    exact he (i s) j G I w hw

/-- **The banks of the pieces and their lengths at the time `T`**, for any listing of the pieces. -/
theorem facts_at {S : Set ℝ} (h0 : T ∈ S) (hG : GoodWalks γ H η S) (hm : MeasureTime (planeArea γ H) η)
    (hp : η.proper) (hs : Function.Surjective η.η) (hA : PiecesAt γ η T) (hco : SameOrderAt γ η T)
    (hr : ∀ e : Side, halfImage η T e = closure (interior (halfImage η T e)))
    (hl : ∀ i : Side, ∀ a ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ InjOn (walk (γ ^ 2) η T i).run (Icc (a - d) (a + d)))
    (he : ∀ (i j : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), ShoreChart (walk (γ ^ 2) η T i) j F J u →
      EdgeRule γ hWin J (chg γ hWin (localCoord F) H))
    (e : Side) (d : CutData) (hd : IsHalfCut γ (wallsAt γ H η T) e d) :
    (∀ U, IsComp (onSphere (win (halfImage η T e))) U ↔ ∃ m, (d.out m).isSome ∧ (d.piece m).U = U) ∧
    (∀ s, shoreLen γ d s = wallLen γ H (halfWalls e (wallsAt γ H η T).2 s)) ∧
    ∀ s m, (d.out m).isSome →
      wallLen γ H (halfWalls e (wallsAt γ H η T).2 s) (Iic ((d.piece m).a s)) = prefixLen γ d.out s m ∧
      wallLen γ H (halfWalls e (wallsAt γ H η T).2 s) (Iic ((d.piece m).b s)) =
        prefixLen γ d.out s m + bankTotal γ (fieldAt d.out m) s := by
  have hF := fun e d hd s => fullLength_at γ H η T h0 hG hm hp hs hA hr hl e d hd s
  have ho := fun e d hd s => order_at γ H η T h0 hG hA hco e d hd s hF
  have hb := fun e d hd m hm s => shores_at γ H η T h0 hG he e d hd m hm s
  have ha : ∀ e : Side, ∀ U, IsComp (onSphere (win (halfImage η T e))) U ↔
      ∃ p, IsPiece planeRegion (halfWalls e (wallsAt γ H η T).2) p ∧ p.U = U := fun e U => by
    rw [halfWalls_wallsAt]; exact hA e U
  set q := wallsAt γ H η T with hq

  have hna : ∀ s, NullSingletonClass (wallLen γ H (halfWalls e q.2 s)) := by
    intro s
    have : ∀ i : Side, halfWalls e q.2 s = walk (γ ^ 2) η T i →
        NullSingletonClass (wallLen γ H (halfWalls e q.2 s)) := by
      intro i hi
      rw [hi]
      exact ⟨(hG.common T h0 i).2.1⟩
    cases e <;> cases s
    all_goals first
      | exact this .left rfl
      | exact this .right rfl
  have hrun : ∀ m, (d.out m).isSome → IsPiece planeRegion (halfWalls e q.2) (d.piece m) := by
    intro m hm
    obtain ⟨⟨l', g⟩, hg'⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l, h', c, hr, hp, -⟩ := hd.1 m l' g hg'
    simp only [RawChain.single] at hr
    split_ifs at hr
    have h3 : q.2 = c := congrArg Prod.snd (Prod.mk.inj (Option.some.inj hr)).2
    rw [h3]
    exact hp
  have htot : ∀ s m, (d.out m).isSome → bankTotal γ (fieldAt d.out m) s =
      wallLen γ H (halfWalls e q.2 s) (Ioo ((d.piece m).a s) ((d.piece m).b s)) := by
    intro s m hm
    have hu : AEMeasurable ((d.piece m).u s) (bankLen γ (fieldAt d.out m) s) := by
      have hc : ContinuousOn ((d.piece m).u s) (Ioi 0) := ((hrun m hm).2 s).2.2.2.2.1
      have h1 : (bankLen γ (fieldAt d.out m) s).restrict (Ioi 0) = bankLen γ (fieldAt d.out m) s := by
        unfold bankLen
        rw [Measure.restrict_restrict measurableSet_Ioi, inter_self]
      rw [← h1]
      exact hc.aemeasurable measurableSet_Ioi
    have h2 := congrArg (fun μ : Measure ℝ => μ univ) (hb e d hd m hm s)
    simp only [Measure.map_apply_of_aemeasurable hu MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at h2
    exact h2
  have key : ∀ s, _ := fun s =>
    haveI := hna s
    sum_intervals (ν := wallLen γ H (halfWalls e q.2 s)) (I := {m | (d.out m).isSome})
      (a := fun m => (d.piece m).a s) (b := fun m => (d.piece m).b s) (l := lab d.out)
      (fun m hm => ((hrun m hm).2 s).2.2.1)
      (fun m hm m' hm' hne => (ho e d hd s).1 m m' hm hm' hne) (ho e d hd s).2
  refine ⟨fun U => ?_, fun s => ?_, fun s m hm => ?_⟩
  · rw [ha e U]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨m, hm, -, hU⟩ := hd.2.2.1 0 0 q.1 q.2 rfl p hp
      exact ⟨m, hm, hU⟩
    · rintro ⟨m, hm, hU⟩
      exact ⟨_, hrun m hm, hU⟩
  · conv_rhs => rw [← (key s).1]
    unfold shoreLen
    congr 1
    funext m
    by_cases hm : (d.out m).isSome
    · rw [ite_eq_left hm, ite_eq_left (show m ∈ {m | (d.out m).isSome} from hm), hb e d hd m hm s]
    · rw [ite_eq_right hm, ite_eq_right (show m ∉ {m | (d.out m).isSome} from hm)]
  · have h1 := (key s).2 m hm
    have hpre : wallLen γ H (halfWalls e q.2 s) (Iic ((d.piece m).a s)) = prefixLen γ d.out s m := by
      rw [h1.1]
      unfold prefixLen
      refine tsum_congr fun j => ?_
      by_cases hj : (d.out j).isSome ∧ lab d.out j < lab d.out m
      · rw [ite_eq_left hj, ite_eq_left (show j ∈ {m | (d.out m).isSome} ∧ _ from hj), htot s j hj.1]
      · rw [ite_eq_right hj, ite_eq_right (show ¬(j ∈ {m | (d.out m).isSome} ∧ _) from hj)]
    exact ⟨hpre, by rw [h1.2, hpre, htot s m hm]⟩

end MoT.Pf.S21_H2so
