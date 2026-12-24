import MoT.S35J3C
import MoT.S34J1A
import MoT.ZipCode

/-!
# Piece 35.J3, part D: the words of the zipper under a dilation

`Fine γ x` collects what is used of one sample; `Fine.words`: for such a sample all words of 35.J3 are the same for every dilation of it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S35J3

open Zip
open Lib.N8_1Fin (Scaled)

variable {γ : ℝ} {s : ℝ≥0} {x : HField × Curve} {U : Set ℂ} {e : Side} {β : Sweep} {f : HField}

/-- What is used of one sample: capacity time, the two walls, 33.J1 (disks, roots, times), every component is a disk of a side, and the boundary
length of the disks can be read in every chart. -/
structure Fine (γ : ℝ) (x : HField × Curve) : Prop where
  drv : ∃ a, Drives a x.2
  walled : Walled x.2
  two : ∀ e U b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U b' →
    For.RDisk.mk γ (bubbleField γ x.1 b) = For.RDisk.mk γ (bubbleField γ x.1 b') ∧ perim γ (bubbleField γ x.1 b) = perim γ (bubbleField γ x.1 b')
  one : ∀ e U U' b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U' b' → closeNat γ x U = closeNat γ x U' → U = U'
  side : ∀ U, IsComp (IGBlueprint.H \ range (capOf x.2).η) U → ∃ e b, IsBubble (capOf x.2) e U b
  nice : ∀ e U b, IsBubble (capOf x.2) e U b → S34J1.Nice γ (bubbleField γ x.1 b)

/-! ### Perimeters -/

/-- **The perimeter is the same in all charts of a component.** -/
theorem perim_chart {F F' : SphereMap} (h : Extended F half (pt '' U)) (h' : Extended F' half (pt '' U)) (hU : U ⊆ IGBlueprint.H)
    (hn : S34J1.Nice γ (chg γ hWin (localCoord F) f)) :
    perim γ (chg γ hWin (localCoord F') f) = perim γ (chg γ hWin (localCoord F) f) := by
  obtain ⟨p, q, r, t, hdet, hM, -⟩ := S13C0.exists_mobius (F := F') (F' := F) (x := F' (pt 0)) (y := F' pole) (x' := F (pt 0)) (y' := F pole)
    ⟨h', rfl, rfl⟩ ⟨h, rfl, rfl⟩ (by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz)
  have hc := S34J1.conf_mob hdet
  have e1 : chg γ hWin (localCoord F') f = chg γ hWin (QuantumZipper.CA.realMobius p q r t) (chg γ hWin (localCoord F) f) := by
    rw [chg_comp γ (conf_chart h hU) hc]
    exact S29N0.chg_congr γ (fun z hz => congrArg value (hM z hz)) f
  unfold perim
  rw [e1, hn.rule p q r t hdet, Measure.map_apply (by unfold S34J1.lineMob; fun_prop) MeasurableSet.univ, preimage_univ]

theorem chart_ex {F : SphereMap} {V : Set ℂ} (h : Extended F half (pt '' V)) : Extended (compChart V) half (pt '' V) :=
  Classical.epsilon_spec (p := fun F => Extended F half (pt '' V)) ⟨F, h⟩

theorem Fine.perim_dl (H : Fine γ x) (hs : 0 < s) (hU : IsComp (IGBlueprint.H \ range (capOf x.2).η) U) :
    compPerim γ (dl γ s x).1 (sc s U) = compPerim γ x.1 U := by
  obtain ⟨e, b, hb⟩ := H.side U hU
  have hn := H.nice e U b hb
  have h1 : Extended (compChart (sc s U)) half (pt '' sc s U) := chart_ex (by rw [pt_sc]; exact ext_post hs hb.chart)
  have h2 : Extended (dilation (s⁻¹ : ℝ≥0) ∘ compChart (sc s U)) half (pt '' U) := by
    have := ext_post (inv_pos.2 hs) h1
    rwa [pt_sc, dil_sc hs] at this
  have h3 : dilation s ∘ (dilation (s⁻¹ : ℝ≥0) ∘ compChart (sc s U)) = compChart (sc s U) := funext fun z => by
    have := dil_dil (inv_pos.2 hs) (compChart (sc s U) z)
    rwa [inv_inv] at this
  unfold compPerim
  rw [perim_chart hb.chart (chart_ex hb.chart) (bub_sub hb) hn, ← perim_chart hb.chart h2 (bub_sub hb) hn, ← chart_field hs h2 (bub_sub hb) x.1, h3]
  rfl

/-! ### The clock -/

theorem Fine.scal (H : Fine γ x) (hs : 0 < s) : Scaled s (capOf x.2) (capOf (dl γ s x).2) :=
  (scaled hs (capOf_spec H.drv) (capOf_spec (drives_dl hs (capOf_spec H.drv)))).1

theorem Fine.count_dl (H : Fine γ x) (hs : 0 < s) (t : ℝ≥0) (ε : ℝ) : cutCount γ (dl γ s x) (s ^ 2 * t) ε = cutCount γ x t ε := by
  have h := H.scal hs
  unfold cutCount
  refine Eq.trans ?_ (ncard_image_of_injective _ (sc_inj hs))
  have key : ∀ U, (IsComp (IGBlueprint.H \ range (capOf (dl γ s x).2).η) (sc s U) ∧ closeCap (capOf (dl γ s x).2) (sc s U) ≤ s ^ 2 * t ∧
      ε < compPerim γ (dl γ s x).1 (sc s U)) ↔ (IsComp (IGBlueprint.H \ range (capOf x.2).η) U ∧ closeCap (capOf x.2) U ≤ t ∧ ε < compPerim γ x.1 U) := by
    intro U
    rw [compl_iff hs h, closeCap_dl hs h, mul_le_mul_iff_right₀ (pow_pos hs 2)]
    refine and_congr_right fun hU => ?_
    rw [H.perim_dl hs hU]
  refine congrArg ncard (Set.ext fun V => ?_)
  constructor
  · intro hV
    rw [← sc_sc' hs V] at hV
    exact ⟨_, (key _).1 hV, sc_sc' hs V⟩
  · rintro ⟨U, hU, rfl⟩
    exact (key U).2 hU

theorem Fine.clock_dl (H : Fine γ x) (hs : 0 < s) (t : ℝ≥0) : natClock γ (dl γ s x) (s ^ 2 * t) = natClock γ x t := by
  have : clockApp γ (dl γ s x) (s ^ 2 * t) = clockApp γ x t := funext fun ε => by unfold clockApp; rw [H.count_dl hs]
  unfold natClock
  rw [this]

theorem Fine.qnt_dl (H : Fine γ x) (hs : 0 < s) (u : ℝ≥0) : qnt γ (dl γ s x) u = s ^ 2 * qnt γ x u := by
  rw [qnt_def, qnt_def, ← sInf_mul (sq_pos' hs)]
  congr 1
  ext t
  constructor
  · intro ht
    obtain ⟨r, rfl⟩ := time_eq hs t
    exact ⟨r, (H.clock_dl hs r ▸ ht : u < natClock γ x r), rfl⟩
  · rintro ⟨r, hr, rfl⟩
    show u < natClock γ (dl γ s x) (s ^ 2 * r)
    rwa [H.clock_dl hs]

theorem Fine.close_dl (H : Fine γ x) (hs : 0 < s) (U : Set ℂ) : closeNat γ (dl γ s x) (sc s U) = closeNat γ x U := by
  unfold closeNat
  rw [closeCap_dl hs (H.scal hs), H.clock_dl hs]

theorem Fine.cut_dl (H : Fine γ x) (hs : 0 < s) (u : ℝ≥0) : deco γ (cutNat γ (dl γ s x) u) = deco γ (cutNat γ x u) := by
  unfold cutNat
  rw [H.qnt_dl hs, S35J3.cut_dl γ hs H.drv, deco_dl hs]

/-! ### The list, the process, the marks -/

theorem Fine.back (H : Fine γ x) (hs : 0 < s) {V : Set ℂ} (h : IsBubble (capOf (dl γ s x).2) e V β) :
    IsBubble (capOf x.2) e (sc s⁻¹ V) (dlSw s⁻¹ β) ∧ bubbleField γ x.1 (dlSw s⁻¹ β) = bubbleField γ (dl γ s x).1 β := by
  refine ⟨IsBubble.dl (inv_pos.2 hs) (inv_scaled hs (H.scal hs)) h, ?_⟩
  have := bubbleField_dl (γ := γ) (inv_pos.2 hs) h (dl γ s x)
  rwa [dl_dl hs] at this

theorem Fine.entry_dl (H : Fine γ x) (hs : 0 < s) {b b' : Sweep} (h : IsBubble (capOf x.2) e U b) (h' : IsBubble (capOf (dl γ s x).2) e (sc s U) b') :
    entry γ (dl γ s x) (sc s U) b' = entry γ x U b := by
  obtain ⟨h1, h2⟩ := H.back hs h'
  rw [sc_sc hs] at h1
  obtain ⟨h3, h4⟩ := H.two e U _ _ h1 h
  unfold entry
  rw [H.close_dl hs, ← h2, h3, h4]

theorem Fine.list_dl (H : Fine γ x) (hs : 0 < s) (e : Side) : cutList γ (dl γ s x) e = cutList γ x e := by
  let E : {U : Set ℂ // ∃ b, IsBubble (capOf x.2) e U b} ≃ {U : Set ℂ // ∃ b, IsBubble (capOf (dl γ s x).2) e U b} :=
    { toFun := fun U => ⟨sc s U.1, let ⟨_, hb⟩ := U.2; ⟨_, S35J3.IsBubble.dl hs (H.scal hs) hb⟩⟩
      invFun := fun V => ⟨sc s⁻¹ V.1, let ⟨_, hb⟩ := V.2; ⟨_, (H.back hs hb).1⟩⟩
      left_inv := fun U => Subtype.ext (sc_sc hs U.1)
      right_inv := fun V => Subtype.ext (sc_sc' hs V.1) }
  refine Measure.ext fun A hA => ?_
  unfold cutList
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA, ← E.tsum_eq]
  refine tsum_congr fun U => ?_
  exact congrArg (fun q => Measure.dirac q A) (H.entry_dl hs U.2.choose_spec (E U).2.choose_spec)

theorem Fine.path_dl (H : Fine γ x) (hs : 0 < s) (e : Side) : netPath γ (dl γ s x) e = netPath γ x e := by
  unfold netPath; rw [H.list_dl hs]

theorem Fine.mark_dl (H : Fine γ x) (hs : 0 < s) (e : Side) : markAt γ (dl γ s x) e = markAt γ x e := by
  funext u
  have key : ∀ q : Set ℂ × Sweep, IsBubble (capOf (dl γ s x).2) e q.1 q.2 ∧ closeNat γ (dl γ s x) q.1 = u →
      IsBubble (capOf x.2) e (sc s⁻¹ q.1) (dlSw s⁻¹ q.2) ∧ closeNat γ x (sc s⁻¹ q.1) = u ∧
        bubbleField γ x.1 (dlSw s⁻¹ q.2) = bubbleField γ (dl γ s x).1 q.2 := fun q hq => by
    obtain ⟨h1, h2⟩ := H.back hs hq.1
    refine ⟨h1, ?_, h2⟩
    rw [← H.close_dl hs, sc_sc' hs]; exact hq.2
  by_cases h : ∃ q : Set ℂ × Sweep, IsBubble (capOf x.2) e q.1 q.2 ∧ closeNat γ x q.1 = u
  · have h' : ∃ q : Set ℂ × Sweep, IsBubble (capOf (dl γ s x).2) e q.1 q.2 ∧ closeNat γ (dl γ s x) q.1 = u := by
      obtain ⟨q, h1, h2⟩ := h
      exact ⟨(sc s q.1, dlSw s q.2), S35J3.IsBubble.dl hs (H.scal hs) h1, by rw [H.close_dl hs]; exact h2⟩
    unfold markAt
    rw [dite_eq_left h, dite_eq_left h']
    obtain ⟨k1, k2, k3⟩ := key _ h'.choose_spec
    have k4 := h.choose_spec
    have k5 := H.one e _ _ _ _ k1 k4.1 (k2.trans k4.2.symm)
    rw [← k3]
    rw [k5] at k1
    exact (H.two e _ _ _ k1 k4.1).1
  · have h' : ¬ ∃ q : Set ℂ × Sweep, IsBubble (capOf (dl γ s x).2) e q.1 q.2 ∧ closeNat γ (dl γ s x) q.1 = u := fun ⟨q, hq⟩ =>
      h ⟨(sc s⁻¹ q.1, dlSw s⁻¹ q.2), (key q hq).1, (key q hq).2.1⟩
    unfold markAt
    rw [dite_eq_right h, dite_eq_right h']

/-- **All words of 35.J3 are the same for every pair which is the same decorated surface.** -/
theorem Fine.words (H : Fine γ x) (x' : HField × Curve) (hx : deco γ x' = deco γ x) :
    (∀ e, forestOf γ x' e = forestOf γ x e ∧ netPath γ x' e = netPath γ x e ∧ markAt γ x' e = markAt γ x e ∧
      ∀ d', IsExtList γ x' e d' → ∃ d, IsExtList γ x e d ∧ d.out = d'.out) ∧
    ∀ u, deco γ (cutNat γ x' u) = deco γ (cutNat γ x u) := by
  obtain ⟨s, hs, rfl⟩ := exists_dl hx
  exact ⟨fun e => ⟨forest_dl hs H.walled e, H.path_dl hs e, H.mark_dl hs e, fun d' hd => isExt_dl hs H.walled hd⟩, H.cut_dl hs⟩

end MoT.S35J3
