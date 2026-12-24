import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.S27OBB

/-! # Definitions and lemmas for `S27OBF` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For MoT.S27F6 MoT.Sec27

variable {γ : ℝ} {A B : Forests γ} {r : RawChain HField} {s t : Side} {i j : ℕ} {y : ℝ} {p : Pos}

def Thread (A : Beaded) : Prop :=
  ∃ L : Set A.X, IsPreconnected L ∧ A.mark ∈ L ∧ (∃ x ∈ L, x ≠ A.mark) ∧ ∀ i, ∀ x ∈ L, x ∉ closure (A.chart i '' points hWin)

theorem Thread.congr {A B : Beaded} (h : SameBeaded γ A B) (H : Thread B) : Thread A := by
  obtain ⟨Φ, e, hm, hc⟩ := h
  obtain ⟨L, h1, h2, ⟨x, h3, h4⟩, h5⟩ := H
  refine ⟨Φ ⁻¹' L, Φ.isPreconnected_preimage.2 h1, by show Φ _ ∈ L; rwa [hm], ⟨Φ.symm x, by show Φ _ ∈ L; rwa [Φ.apply_symm_apply], fun h => h4 ?_⟩,
    fun i z hz hz' => h5 (e i) _ hz ?_⟩
  · rw [← hm, ← h, Φ.apply_symm_apply]
  · refine closure_mono ?_ (image_closure_subset_closure_image Φ.continuous (mem_image_of_mem Φ hz'))
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨ψ, g1, -, g3⟩ := hc i
    rw [g3 w hw]
    exact mem_image_of_mem _ (g1.2.mapsTo hw)

/-! ## A background with beads -/

theorem pos_le (hj : (r j).isSome) (h : lab r j < lab r i) (t : Side) (x : ℝ) : bankPos γ r t j x ≤ bankPos γ r t i 0 := by
  refine le_trans ?_ (le_add_right le_rfl)
  have h1 : bankLen γ (fieldAt r j) t (Ioc 0 x) ≤ bankTotal γ (fieldAt r j) t := measure_mono (subset_univ _)
  refine (add_le_add le_rfl h1).trans ?_
  rw [ENNReal.tsum_eq_add_tsum_ite (f := fun k => if (r k).isSome ∧ lab r k < lab r i then bankTotal γ (fieldAt r k) t else 0) j,
    ite_eq_left ⟨hj, h⟩, add_comm]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
  by_cases hk : (r k).isSome ∧ lab r k < lab r j
  · rw [ite_eq_left hk, ite_eq_right (fun e => by rw [e] at hk; exact lt_irrefl _ hk.2), ite_eq_left ⟨hk.1, hk.2.trans h⟩]
  · rw [ite_eq_right hk]; exact zero_le

/-- A position inside the bank of the bead `i` is a boundary point of this bead. -/
theorem bank_mid (hl : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) (hi : (r i).isSome) (h0 : bankVec γ r t y i ≠ pt 0)
    (h1 : bankVec γ r t y i ≠ pole) : ∃ u : ℝ, bankVec γ r t y = (beadPt r i (realPt u)).2.1 := by
  have h2 : ¬ ENNReal.ofReal y ≤ bankPos γ r t i 0 := fun h => h0 (by unfold bankVec; rw [ite_eq_left hi, ite_eq_left h])
  have h3 : ∃ x > 0, ENNReal.ofReal y ≤ bankPos γ r t i x := by
    by_contra h
    exact h1 (by unfold bankVec; rw [ite_eq_left hi, ite_eq_right h2, ite_eq_right h])
  refine ⟨t.sign * sInf {x | 0 < x ∧ ENNReal.ofReal y ≤ bankPos γ r t i x}, funext fun j => ?_⟩
  show bankVec γ r t y j = if j = i then _ else if (r j).isSome ∧ lab r j < lab r i then pole else pt 0
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl]
    unfold bankVec
    rw [ite_eq_left hi, ite_eq_right h2, ite_eq_left h3]
  rw [ite_eq_right hji]
  by_cases hj : (r j).isSome
  · unfold bankVec
    rw [ite_eq_left hj]
    rcases lt_trichotomy (lab r j) (lab r i) with h | h | h
    · have h4 : ∀ x, ¬ ENNReal.ofReal y ≤ bankPos γ r t j x := fun x h5 => h2 (h5.trans (pos_le hj h t x))
      rw [ite_eq_right (h4 0), ite_eq_right (fun ⟨x, _, h5⟩ => h4 x h5), ite_eq_left ⟨hj, h⟩]
    · exact absurd (hl j i hj hi h) hji
    · obtain ⟨x, -, h5⟩ := h3
      rw [ite_eq_left (h5.trans (pos_le hi h t x)), ite_eq_right fun h6 => h.not_gt h6.2]
  · unfold bankVec
    rw [ite_eq_right hj, ite_eq_right fun h6 => hj h6.1]

theorem bead_cont (r : RawChain HField) (i : ℕ) : Continuous (beadPt r i) := by
  refine continuous_const.prodMk (Continuous.prodMk (continuous_pi fun j => ?_) continuous_const)
  by_cases h : j = i
  · simp only [h, ite_true]; exact continuous_id
  · simp only [h, ite_false]; exact continuous_const

theorem disk_cont (r : RawChain HField) (G : Forest γ s) (v : ℝ≥0) : Continuous (diskPt γ r G v) :=
  continuous_const.prodMk (continuous_const.prodMk (continuous_const.update s (continuous_const.update v continuous_id)))

theorem onBank_some (hi : (r i).isSome) (t : Side) (y : ℝ) : onBank γ r t y = (0, bankVec γ r t y) :=
  ite_eq_right fun h => by rw [h i] at hi; exact absurd hi (by simp)

/-- With all disk coordinates at the root, and the coordinate of the bead `i` between its two marks: a point of the closed bead. -/
theorem pts_mid (hl : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) (hi : (r i).isSome) (hp : p ∈ pts γ r A)
    (h : ∀ s G v, A s = some G → v ∈ jumps G.path → p.2.2 s v = pole) (h0 : p.2.1 i ≠ pt 0) (h1 : p.2.1 i ≠ pole) :
    ∃ w ∈ closure (pt '' {z : ℂ | 0 < z.im}), p = beadPt r i w := by
  rcases hp with rfl | ((⟨j, z, hj, hz, rfl⟩ | ⟨S, hS, rfl⟩) | ⟨s, G, t, hG, rfl⟩) | ⟨s, G, v, z, hG, hv, hz, rfl⟩
  · exact absurd rfl h0
  · by_cases hij : i = j
    · subst hij
      exact ⟨pt z, by rw [closure_half]; exact Or.inr ⟨z, hz, rfl⟩, rfl⟩
    · have h2 : (beadPt r j (pt z)).2.1 i = if (r i).isSome ∧ lab r i < lab r j then pole else pt 0 := ite_eq_right hij
      rw [h2] at h0 h1
      split_ifs at h0 h1
      · exact absurd rfl h1
      · exact absurd rfl h0
  · have h2 : (cutPt r S).2.1 i = if (r i).isSome ∧ i ∈ S then pole else pt 0 := rfl
    rw [h2] at h0 h1
    split_ifs at h0 h1
    · exact absurd rfl h1
    · exact absurd rfl h0
  · have h2 : G.vec t = fun _ => pole := funext fun v => by
      by_cases hv : v ∈ jumps G.path
      · have := h s G v hG hv
        rwa [contourPt_side] at this
      · exact vec_off hv t
    have h3 : (contourPt γ r G t).2.1 = bankVec γ r s.opp (lineCoord G.path t) := congrArg Prod.snd (onBank_some hi _ _)
    rw [h3] at h0 h1
    obtain ⟨u, hu⟩ := bank_mid hl hi h0 h1
    refine ⟨realPt u, line_mem_closure (Or.inr ⟨u, rfl⟩), Prod.ext (show (onBank γ r _ _).1 = 0 by rw [onBank_some hi]) (Prod.ext (h3.trans hu) ?_)⟩
    show Function.update (fun _ _ => pole) s (G.vec t) = fun _ _ => pole
    rw [h2]
    exact Function.update_eq_self (f := fun (_ : Side) (_ : ℝ≥0) => pole) s
  · have := h s G v hG hv
    rw [diskPt_at] at this
    exact absurd this (OnePoint.coe_ne_infty _)

theorem chain_thread (hl : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) (H : ∀ s G, A s = some G → Reg G) (hr : (r i).isSome) :
    ¬ Thread (glued γ r A) := by
  rintro ⟨L, hL, h0, ⟨x, hx, hne⟩, hd⟩
  change Set (pts γ r A) at L
  have hbead : ∀ j (hj : (r j).isSome) (p : pts γ r A), ∀ w ∈ closure (pt '' {z : ℂ | 0 < z.im}), p.1 = beadPt r j w → p ∉ L := fun j hj p w hw he hp => by
    refine hd (.inl ⟨j, hj⟩) p hp ?_
    refine closure_subtype.2 ?_
    rw [he]
    refine closure_mono ?_ (image_closure_subset_closure_image (bead_cont r j) (mem_image_of_mem _ hw))
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : (0 : ℝ) < z.im := hz
    have hm : beadPt r j (pt z) ∈ pts γ r A := Or.inr (Or.inl (Or.inl (Or.inl ⟨j, z, hj, hz'.le, rfl⟩)))
    exact ⟨⟨_, hm⟩, ⟨z, hz, dite_eq_left hm⟩, rfl⟩
  have hdisk : ∀ s G v, A s = some G → v ∈ jumps G.path → ∀ p : pts γ r A, ∀ w ∈ closure (pt '' {z : ℂ | 0 < z.im}), p.1 = diskPt γ r G v w → p ∉ L :=
      fun s G v hG hv p w hw he hp => by
    refine hd (.inr ⟨(s, v), by show v ∈ (A s).elim ∅ _; rw [hG]; exact hv⟩) p hp ?_
    refine closure_subtype.2 ?_
    rw [he]
    refine closure_mono ?_ (image_closure_subset_closure_image (disk_cont r G v) (mem_image_of_mem _ hw))
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hm : diskPt γ r G v (pt z) ∈ pts γ r A := Or.inr (Or.inr ⟨s, G, v, z, hG, hv, hz, rfl⟩)
    have he : (A s).elim origin (fun G => diskPt γ r G v (pt z)) = diskPt γ r G v (pt z) := by rw [hG]; rfl
    refine ⟨⟨_, hm⟩, ⟨z, hz, ?_⟩, rfl⟩
    refine Eq.trans (dite_eq_left (c := (A s).elim origin (fun G => diskPt γ r G v (pt z)) ∈ pts γ r A) (by rw [he]; exact hm)) (Subtype.ext he)
  -- the coordinates of the disks are constant
  have hc : ∀ s G v, A s = some G → v ∈ jumps G.path → ∀ p ∈ L, p.1.2.2 s v = pole := fun s G v hG hv => by
    have hcl : ∀ p : pts γ r A, p.1.2.2 s v ∈ closure (pt '' {z : ℂ | 0 < z.im}) := fun p => by
      have hvec : ∀ t, G.vec t v ∈ closure (pt '' {z : ℂ | 0 < z.im}) := fun t => onCircle_closure (H s G hG) hv (height_mem (H s G hG).path v t)
      rcases side_cases hG p.2 with ⟨t, h⟩ | ⟨v', hv', z, hz, h⟩ | h
      · rw [h, contourPt_side]; exact hvec t
      · rw [h]
        by_cases hvv : v = v'
        · subst hvv; rw [diskPt_at]; exact subset_closure (mem_image_of_mem pt hz)
        · rw [diskPt_ne hvv]; exact hvec _
      · rw [h]; exact pole_mem
    have hcont : Continuous fun p : pts γ r A => p.1.2.2 s v := (cont_side s v).comp continuous_subtype_val
    by_contra hn
    push Not at hn
    obtain ⟨z, hz, hzn⟩ := hn
    have hin : ∀ p ∈ L, p.1.2.2 s v = pole → p ∈ interior {p : pts γ r A | p.1.2.2 s v = pole} := fun p hp h => by
      rw [mem_interior_iff_mem_nhds]
      have h2 : p.1 ≠ diskPt γ r G v (p.1.2.2 s v) := fun h3 => hdisk s G v hG hv p _ (hcl p) h3 hp
      filter_upwards [continuous_subtype_val.continuousAt.eventually (loc (H s G hG) hG p.2 hv h2)] with p' h4
      exact (h4 p'.2).trans h
    obtain ⟨w, -, h1, h2⟩ := hL _ _ isOpen_interior (isOpen_compl_singleton.preimage hcont)
      (fun p hp => (em (p.1.2.2 s v = pole)).elim (fun h => Or.inl (hin p hp h)) fun h => Or.inr h) ⟨_, h0, hin _ h0 rfl⟩ ⟨z, hz, hzn⟩
    exact h2 (show w ∈ {p : pts γ r A | p.1.2.2 s v = pole} from interior_subset h1)
  -- the coordinate of some bead moves
  have hb : ∃ j, (r j).isSome ∧ x.1.2.1 j ≠ pt 0 := by
    by_contra hn
    push Not at hn
    refine hne (Subtype.ext ?_)
    show x.1 = origin
    have hno : ∀ j, x.1.2.1 j = pt 0 := fun j => by
      by_cases hj : (r j).isSome
      · exact hn j hj
      · rcases x.2 with h | ((⟨k, z, hk, hz, h⟩ | ⟨S, hS, h⟩) | ⟨s, G, t, hG, h⟩) | ⟨s, G, v, z, hG, hv, hz, h⟩
        · rw [h]; rfl
        · rw [h]
          show (if j = k then _ else if (r j).isSome ∧ _ then _ else _) = _
          rw [ite_eq_right (fun e : j = k => hj (by rw [e]; exact hk)), ite_eq_right fun e => hj e.1]
        · rw [h]; exact ite_eq_right fun e => hj e.1
        · rw [h]; show (onBank γ r _ _).2 j = _; rw [onBank_some hr]; exact ite_eq_right hj
        · rw [h]; show (onBank γ r _ _).2 j = _; rw [onBank_some hr]; exact ite_eq_right hj
    refine Prod.ext ?_ (Prod.ext (funext hno) (funext fun s => funext fun v => ?_))
    · rcases x.2 with h | ((⟨k, z, hk, hz, h⟩ | ⟨S, hS, h⟩) | ⟨s, G, t, hG, h⟩) | ⟨s, G, v, z, hG, hv, hz, h⟩
      · rw [h]
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]; show (onBank γ r _ _).1 = 0; rw [onBank_some hr]
      · rw [h]; show (onBank γ r _ _).1 = 0; rw [onBank_some hr]
    · by_cases hs : ∃ G, A s = some G ∧ v ∈ jumps G.path
      · obtain ⟨G, hG, hv⟩ := hs
        exact hc s G v hG hv x hx
      · cases hG : A s with
        | some G =>
          have hv : v ∉ jumps G.path := fun hv => hs ⟨G, hG, hv⟩
          rcases side_cases hG x.2 with ⟨t, h⟩ | ⟨v', hv', z, hz, h⟩ | h
          · rw [h, contourPt_side]; exact vec_off hv t
          · rw [h, diskPt_ne (fun e : v = v' => hv (by rw [e]; exact hv'))]; exact vec_off hv _
          · rw [h]; rfl
        | none =>
          rcases x.2 with h | ((⟨k, z, hk, hz, h⟩ | ⟨S, hS, h⟩) | ⟨s', G, t, hG', h⟩) | ⟨s', G, v', z, hG', hv, hz, h⟩
          · rw [h]
          · rw [h]; rfl
          · rw [h]; rfl
          · rw [h, contourPt_other (fun e => by rw [e, hG'] at hG; cases hG)]; rfl
          · rw [h, diskPt_other (fun e => by rw [e, hG'] at hG; cases hG)]; rfl
  obtain ⟨j, hj, hxj⟩ := hb
  have hcj : Continuous fun p : pts γ r A => p.1.2.1 j := (continuous_apply j).comp ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)
  have hall : ∀ p ∈ L, p.1.2.1 j = pt 0 ∨ p.1.2.1 j = pole := fun p hp => by
    by_contra hn
    rw [not_or] at hn
    obtain ⟨w, hw, he⟩ := pts_mid hl hj p.2 (fun s G v hG hv => hc s G v hG hv p hp) hn.1 hn.2
    exact hbead j hj p w hw he hp
  obtain ⟨w, -, h1, h2⟩ := isPreconnected_closed_iff.1 hL _ _ (isClosed_singleton.preimage hcj) (isClosed_singleton.preimage hcj)
    (fun p hp => hall p hp) ⟨_, h0, rfl⟩ ⟨x, hx, (hall x hx).resolve_left hxj⟩
  exact OnePoint.coe_ne_infty (0 : ℂ) ((show w.1.2.1 j = pt 0 from h1).symm.trans h2)

end MoT.S27OB
