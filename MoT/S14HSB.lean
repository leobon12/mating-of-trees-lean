import MoT.S14HSA

/-!
# The glued space as a quotient, part B: the natural map and the quotient (deterministic)

`gmap`: the natural map; `gmap_pasting`: it is a closed quotient map with the fibres of `~`. `quotient_of_base`: all clauses of `GluedIsQuotient`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S14HS

open MoT.For MoT.Lev MoT.S27OC MoT.S27F6

variable {γ : ℝ} {r : RawChain HField} {F : Forests γ} {s t : Side} {x : Pos}

theorem natural_mem (B : Base γ r F) : ∀ x : Pieces γ r F, natural γ r F x ∈ pts γ r F
  | .inl q => back_sub B q.2
  | .inr ⟨_, p⟩ => att_mem B p.2

/-- The natural map into the glued space. -/
def gmap (B : Base γ r F) (x : Pieces γ r F) : ↥(pts γ r F) := ⟨natural γ r F x, natural_mem B x⟩

theorem gmap_inl (B : Base γ r F) (q : ↥(backSpace γ r)) : (gmap B (.inl q)).1 = q.1 := rfl
theorem gmap_inr (B : Base γ r F) (s : Side) (p : ↥(forestSpace (F s))) : (gmap B (.inr ⟨s, p⟩)).1 = att γ r s p.1 := rfl

section Maps
variable (B : Base γ r F) (hF : Regs F)
include hF

/-- A point of a line is identified with the point of the bank. -/
theorem glue_flat {p : ↥(forestSpace (F s))} (h : p.1.2.2 = flat) {q : ↥(backSpace γ r)} (hq : q.1 = att γ r s p.1) :
    Glue γ r F (.inr ⟨s, p⟩) (.inl q) := by
  obtain ⟨G, hG, hp⟩ := forest_mem p.2
  exact .line s G hG p.1.1 (filled_coord (hF s G hG) hp).1 p q (flat_line (hF s G hG) hp h) (hq.trans (att_flat h))

theorem gmap_of_glue {x y : Pieces γ r F} (h : Glue γ r F x y) : gmap B x = gmap B y := by
  obtain ⟨s, G, hG, y, hy, p, q, hp, hq⟩ := h
  refine Subtype.ext ?_
  rw [gmap_inr, gmap_inl, hq, hp, line_flat (hF s G hG) hy]; rfl

theorem gmap_fibres (x y : Pieces γ r F) : gmap B x = gmap B y ↔ (gluing γ r F) x y := by
  constructor
  · intro h
    have h := congrArg Subtype.val h
    rcases x with q | ⟨s, p⟩ <;> rcases y with q' | ⟨s', p'⟩
    · obtain rfl : q = q' := Subtype.ext h
      exact .refl _
    · have h : q.1 = att γ r s' p'.1 := h
      exact .symm _ _ (.rel _ _ (glue_flat hF ((congrArg (fun x : Pos => x.2.2) h).symm.trans (back_flat q.2)) h))
    · have h : att γ r s p.1 = q'.1 := h
      exact .rel _ _ (glue_flat hF ((congrArg (fun x : Pos => x.2.2) h).trans (back_flat q'.2)) h.symm)
    · have h : att γ r s p.1 = att γ r s' p'.1 := h
      by_cases hs : s = s'
      · subst hs
        obtain rfl : p = p' := Subtype.ext (att_inj B hF p.2 p'.2 h)
        exact .refl _
      · have h2 : (att γ r s p.1).2.2 = (att γ r s' p'.1).2.2 := by rw [h]
        have h2 : p.1.2.2 = p'.1.2.2 := h2
        have h3 : p.1.2.2 = flat := by
          obtain ⟨G, hG, hp⟩ := forest_mem p.2
          obtain ⟨G', hG', hp'⟩ := forest_mem p'.2
          funext e
          by_cases he : e = s
          · rw [h2]; exact (filled_coord (hF s' G' hG') hp').2.2 e fun h => hs (he.symm.trans h)
          · exact (filled_coord (hF s G hG) hp).2.2 e he
        have hq : att γ r s p.1 ∈ backSpace γ r := flat_back B hF (att_mem B p.2) h3
        exact .trans _ (.inl ⟨_, hq⟩) _ (.rel _ _ (glue_flat hF h3 rfl)) (.symm _ _ (.rel _ _ (glue_flat hF (h2 ▸ h3) h)))
  · intro h
    induction h with
    | rel x y h => exact gmap_of_glue B hF h
    | refl x => rfl
    | symm x y _ h => exact h.symm
    | trans x y z _ _ h h' => exact h.trans h'

theorem gmap_forest (s : Side) : IsClosedEmbedding fun p : ↥(forestSpace (F s)) => gmap B (.inr ⟨s, p⟩) :=
  .of_continuous_injective_isClosedMap (forest_proper B hF s).continuous (fun p q h => Subtype.ext (att_inj B hF p.2 q.2 (congrArg Subtype.val h)))
    (forest_proper B hF s).isClosedMap

theorem gmap_back : IsClosedEmbedding fun q : ↥(backSpace γ r) => gmap B (.inl q) := back_closed B hF

theorem gmap_continuous : Continuous (gmap B) :=
  continuous_sum_dom.2 ⟨(gmap_back B hF).continuous, continuous_sigma fun s => (gmap_forest B hF s).continuous⟩

omit hF in
theorem gmap_onto : Function.Surjective (gmap B) := fun x => by
  rcases (B.cover x.1).1 x.2 with h | ⟨s, G, hG, p, hp, h⟩
  · exact ⟨.inl ⟨x.1, h⟩, rfl⟩
  · exact ⟨.inr ⟨s, p, by rw [forest_eq hG]; exact hp⟩, Subtype.ext h.symm⟩

theorem gmap_closed : IsClosedMap (gmap B) := by
  refine isClosedMap_sum.2 ⟨(gmap_back B hF).isClosedMap, fun A hA => ?_⟩
  have e : (fun p : Σ s : Side, ↥(forestSpace (F s)) => gmap B (.inr p)) '' A =
      ⋃ s : Side, (fun p : ↥(forestSpace (F s)) => gmap B (.inr ⟨s, p⟩)) '' ((fun p => (⟨s, p⟩ : Σ s : Side, ↥(forestSpace (F s)))) ⁻¹' A) := by
    ext x
    simp only [mem_image, mem_iUnion, mem_preimage]
    exact ⟨by rintro ⟨⟨s, p⟩, h, rfl⟩; exact ⟨s, p, h, rfl⟩, by rintro ⟨s, p, h, rfl⟩; exact ⟨⟨s, p⟩, h, rfl⟩⟩
  rw [e]
  have : Finite Side := Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => by
    cases s
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  exact isClosed_iUnion_of_finite fun s => (gmap_forest B hF s).isClosedMap _ (hA.preimage continuous_sigmaMk)

theorem gmap_finite (x : ↥(pts γ r F)) : (gmap B ⁻¹' {x}).Finite := by
  have h1 : ((fun q : ↥(backSpace γ r) => gmap B (.inl q)) ⁻¹' {x}).Finite := (finite_singleton x).preimage (gmap_back B hF).injective.injOn
  have h2 : ∀ s, ((fun p : ↥(forestSpace (F s)) => gmap B (.inr ⟨s, p⟩)) ⁻¹' {x}).Finite := fun s =>
    (finite_singleton x).preimage (gmap_forest B hF s).injective.injOn
  refine ((h1.image Sum.inl).union (((h2 .left).image fun p => Sum.inr ⟨.left, p⟩).union ((h2 .right).image fun p => Sum.inr ⟨.right, p⟩))).subset ?_
  rintro (q | ⟨s, p⟩) h
  · exact .inl ⟨q, h, rfl⟩
  · cases s
    · exact .inr (.inl ⟨p, h, rfl⟩)
    · exact .inr (.inr ⟨p, h, rfl⟩)

theorem gmap_quotient : IsQuotientMap (gmap B) := (gmap_closed B hF).isQuotientMap (gmap_continuous B hF) (gmap_onto B)

theorem gmap_pasting : IsPasting γ r F (gmap B) where
  coords _ := rfl
  bead q i w h := h
  contour s G p t hG h := by rw [gmap_inr, h, contourPt_eq]; rfl
  disk s G p v w hG h := by rw [gmap_inr, h, diskPt_eq]; rfl
  continuous := gmap_continuous B hF
  onto := gmap_onto B
  fibres := gmap_fibres B hF
  quotient := gmap_quotient B hF
  closed := gmap_closed B hF
  finite := gmap_finite B hF

/-- The induced homeomorphism. -/
theorem exists_homeo : ∃ Φ : Pasted γ r F ≃ₜ ↥(pts γ r F), ∀ x, Φ (paste γ r F x) = gmap B x := by
  let f : Pasted γ r F → ↥(pts γ r F) := Quotient.lift (gmap B) fun x y h => (gmap_fibres B hF x y).2 h
  have hq : IsQuotientMap (paste γ r F) := isQuotientMap_quotient_mk'
  have h1 : IsQuotientMap f := IsQuotientMap.of_comp (g := f) (f := paste γ r F) hq.continuous
    ((gmap_continuous B hF).quotient_lift _) (gmap_quotient B hF)
  have h2 : Function.Injective f := fun a b => by
    induction a using Quotient.inductionOn with | _ x
    induction b using Quotient.inductionOn with | _ y
    exact fun h => Quotient.sound ((gmap_fibres B hF x y).1 h)
  exact ⟨(Equiv.ofBijective f ⟨h2, h1.surjective⟩).toHomeomorph fun s => h1.isOpen_preimage, fun x => rfl⟩

include B in
/-- **All clauses**, from the properties of the background. -/
theorem quotient_of_base (hb : ∀ i, (r i).isSome → ∃ β : ↥(closedBead r i) → ↥(backSpace γ r), IsClosedEmbedding β ∧ ∀ w, (β w).1 = beadPt r i w) :
    GluedIsQuotient γ r F := by
  obtain ⟨Φ, hΦ⟩ := exists_homeo B hF
  have e : ∀ x, Φ.symm (gmap B x) = paste γ r F x := fun x => by rw [← hΦ, Φ.symm_apply_apply]
  have k1 : IsClosedEmbedding fun q => paste γ r F (.inl q) := by
    simpa only [Function.comp_def, e] using Φ.symm.isClosedEmbedding.comp (gmap_back B hF)
  have k2 : ∀ s, IsClosedEmbedding fun p => paste γ r F (.inr ⟨s, p⟩) := fun s => by
    simpa only [Function.comp_def, e] using Φ.symm.isClosedEmbedding.comp (gmap_forest B hF s)
  refine ⟨⟨gmap B, gmap_pasting B hF, Φ, hΦ⟩, Φ.symm.t2Space, k1, k2, fun i hi => ?_, fun s G hG v hv => ?_, fun s => ?_⟩
  · obtain ⟨β, h1, h2⟩ := hb i hi
    exact ⟨_, k1.comp h1, fun w => ⟨β w, h2 w, rfl⟩⟩
  · have hm : ∀ w : ↥(closure (pt '' {z : ℂ | 0 < z.im})), diskPt γ bare G v w ∈ forestSpace (F s) := fun w => by
      rw [forest_eq hG, filled_eq (hF s G hG)]
      exact .inr (mem_iUnion₂.2 ⟨v, hv, mem_image_of_mem _ w.2⟩)
    have : CompactSpace ↥(closure (pt '' {z : ℂ | 0 < z.im})) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
    have h1 : IsClosedEmbedding fun w : ↥(closure (pt '' {z : ℂ | 0 < z.im})) => (⟨diskPt γ bare G v w, hm w⟩ : ↥(forestSpace (F s))) := by
      refine Continuous.isClosedEmbedding (((diskPt_cont G v).comp continuous_subtype_val).subtype_mk _) fun w w' h => Subtype.ext ?_
      have h := congrArg Subtype.val h
      dsimp only at h
      rw [diskPt_eq, diskPt_eq, pos_ext] at h
      simpa using h.2 v
    exact ⟨_, (k2 s).comp h1, fun w => ⟨⟨_, hm w⟩, rfl, rfl⟩⟩
  · refine ⟨_, k1.comp (ray_closed B s.opp), fun y => ⟨⟨_, rfl, rfl⟩, fun G hG => ?_⟩⟩
    have hm : linePos γ bare G y ∈ forestSpace (F s) := by rw [forest_eq hG]; exact S31B4.contour_filled G _
    exact ⟨⟨_, hm⟩, rfl, Quotient.sound (.symm _ _ (.rel _ _ (.line s G hG y y.2 _ _ rfl rfl)))⟩

end Maps

/-- Closed beads are closed in the background. -/
theorem bead_closed (H : Good γ r) {i : ℕ} (hi : (r i).isSome) :
    ∃ β : ↥(closedBead r i) → ↥(backSpace γ r), IsClosedEmbedding β ∧ ∀ w, (β w).1 = beadPt r i w := by
  have hHc : ∀ {w}, w ∈ closedBead r i → w ∈ Hc := fun {w} h => mem_Hc.2 (h.elim .inr fun h => .inl h.1)
  have hm : ∀ {w}, w ∈ closedBead r i → beadPt r i w ∈ backSpace γ r := fun {w} h => by
    refine (back_iff H).2 ⟨bv r i w, ?_, rfl⟩
    by_cases hw : w = pole
    · subst hw
      obtain ⟨j, hj, hl⟩ : ∃ j, (r j).isSome ∧ lab r i < lab r j := by
        rcases h with ⟨z, -, h⟩ | h
        · exact absurd h.symm (OnePoint.coe_ne_infty z)
        · exact h.2
      have e : ∀ k, bv r i pole k = if (r k).isSome ∧ lab r k ≤ lab r i then pole else pt 0 := fun k => by
        by_cases hk : k = i
        · subst hk; rw [bv_self, ite_eq_left ⟨hi, le_rfl⟩]
        · rw [bv_other hk]
          exact ite_congr (propext ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, lt_of_le_of_ne h.2 fun e => hk (H.labels k i h.1 hi e)⟩⟩) (fun _ => rfl) fun _ => rfl
      refine ⟨fun k hk => by rw [e, ite_eq_right fun h => hk h.1], fun k => ?_, fun k l hk hl' hkl => ?_, j, hj, ?_⟩
      · rw [e, mem_Hc]
        split_ifs
        · exact .inl rfl
        · exact .inr ⟨0, by simp, rfl⟩
      · rw [e, e]
        by_cases h1 : lab r k ≤ lab r i
        · left; rw [ite_eq_left ⟨hk, h1⟩]
        · right; rw [ite_eq_right fun h => h1 (hkl.le.trans h.2)]
      · rw [e, ite_eq_right fun h => absurd hl (not_lt.2 h.2)]; exact zero_ne_pole
    · exact bv_mem hi (hHc h) hw
  have hb : Continuous (beadPt r i) := by
    refine continuous_const.prodMk (Continuous.prodMk (continuous_pi fun j => ?_) continuous_const)
    by_cases hj : j = i
    · simp only [hj, ite_true]; exact continuous_id
    · simp only [hj, ite_false]; exact continuous_const
  have hc : Continuous fun w : ↥(closedBead r i) => (⟨beadPt r i w, hm w.2⟩ : ↥(backSpace γ r)) := (hb.comp continuous_subtype_val).subtype_mk _
  have hinj : ∀ {w w'}, beadPt r i w = beadPt r i w' → w = w' := fun {w w'} h => by
    have := congrFun (congrArg (fun x : Pos => x.2.1) h) i
    simpa [beadPt] using this
  refine ⟨_, .of_continuous_injective_isClosedMap hc (fun w w' h => Subtype.ext (hinj (congrArg Subtype.val h)))
    (IsProperMap.isClosedMap (isProperMap_iff_ultrafilter.2 ⟨hc, fun 𝒰 x h => ?_⟩)), fun w => rfl⟩
  obtain ⟨w, hw, hw'⟩ := (isClosed_closure.isCompact : IsCompact Hc).ultrafilter_le_nhds (𝒰.map Subtype.val) (le_principal_iff.2 (by
    show ∀ᶠ w : ↥(closedBead r i) in 𝒰, w.1 ∈ _
    exact Eventually.of_forall fun w => hHc w.2))
  have h1 : x.1 = beadPt r i w := tendsto_nhds_unique ((continuous_subtype_val.tendsto x).comp h) ((hb.tendsto w).comp hw')
  have h2 : w ∈ closedBead r i := by
    rcases mem_Hc.1 hw with rfl | h
    · refine .inr ⟨rfl, ?_⟩
      obtain ⟨c, hc, h3⟩ := (back_iff H).1 x.2
      obtain ⟨j, hj, hne⟩ := hc.2.2.2
      have h4 : c = bv r i pole := congrArg (fun x : Pos => x.2.1) (h3.symm.trans h1)
      have hji : j ≠ i := fun e => hne (by rw [h4, e, bv_self])
      rw [h4, bv_other hji] at hne
      exact ⟨j, hj, lt_of_not_ge fun hle => hne (ite_eq_left ⟨hj, lt_of_le_of_ne hle fun e => hji (H.labels j i hj hi e)⟩)⟩
    · exact .inl h
  exact ⟨⟨w, h2⟩, Subtype.ext h1.symm, by rw [nhds_subtype_eq_comap]; exact map_le_iff_le_comap.1 hw'⟩

end MoT.S14HS
