import MoT.Sk35Def

/-!
# Piece 35.S4b, part A: the description of one side follows a shift of the code

The signed shift by `u` moves the code, the contour and the names of the disks; space and disks stay. (Same statement as `Sk35Test.isSlide_shift`;
repeated here because this file must not import the join files.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S4B

open Sk35

variable {γ : ℝ}

theorem jump_shift (y : ℝ → ℝ) (u r : ℝ) : Lev.jump (fun t => y (u + t) - y u) r = Lev.jump y (u + r) := by
  have hm : map (fun t => u + t) (𝓝[<] r) = 𝓝[<] (u + r) := by
    have := (Homeomorph.addLeft u).isEmbedding.map_nhdsWithin_eq (Iio r) r
    simp at this ⊢
  have hl : Function.leftLim (fun t => y (u + t) - y u) r = Function.leftLim y (u + r) - y u := by
    by_cases H : ∃ l, Tendsto y (𝓝[<] (u + r)) (𝓝 l)
    · obtain ⟨l, hl⟩ := H
      rw [leftLim_eq_of_tendsto hl]
      refine leftLim_eq_of_tendsto (Tendsto.sub_const ?_ _)
      rw [← hm] at hl
      exact hl
    · rw [leftLim_eq_of_not_tendsto _ H]
      refine leftLim_eq_of_not_tendsto _ ?_
      rintro ⟨l, hl⟩
      refine H ⟨l + y u, ?_⟩
      rw [← hm, tendsto_map'_iff]
      exact (hl.add_const (y u)).congr fun x => sub_add_cancel _ _
  show y (u + r) - y u - _ = y (u + r) - _
  rw [hl]; ring

theorem isSlide_shift {e : Side} {s : Zip.SideCode γ} {X : Set For.Pos} {Q : ℝ → For.Pos} {Dk : ℝ → (Sph → For.Pos) → HField → Prop}
    (A : IsSlide γ e s X Q Dk) (u : ℝ) : IsSlide γ e (s.shift u) X (fun t => Q (u + t)) (fun r => Dk (u + r)) := by
  have hj : ∀ r, Lev.jump (s.shift u).path r = Lev.jump s.path (u + r) := jump_shift s.path u
  have hQ : range (fun t => Q (u + t)) = range Q := (Homeomorph.addLeft u).surjective.range_comp Q
  have hp : ∀ t, (s.shift u).path t = s.path (u + t) - s.path u := fun _ => rfl
  refine
    { cont := A.cont.comp (continuous_const.add continuous_id)
      proper := fun K hK hc => (Homeomorph.addLeft u).isCompact_preimage.2 (A.proper K hK hc)
      union := ?_
      metr := A.metr
      closed := fun r => A.closed (u + r)
      open_inj := fun r φ g h => hQ.symm ▸ A.open_inj _ φ g h
      open_disj := fun r φ g r' φ' g' h h' hr => A.open_disj _ φ g _ φ' g' h h' fun h => hr (add_left_cancel h)
      uniq := fun r => A.uniq (u + r)
      bdry := fun r φ g h => by rw [hj]; exact A.bdry _ φ g h
      chart := fun r => A.chart (u + r)
      shrink := fun r φ g w hr hD => A.shrink (fun n => u + r n) φ g w (fun a b h => hr (add_left_cancel h)) hD
      cadlag := ?_
      low := fun r m => ?_
      fibre := fun t t' h => ?_
      disk := fun r h => A.disk _ (by have h' : Lev.jump (s.shift u).path r < 0 := h; rw [hj] at h'; exact h')
      mark := fun r φ g h => ?_
      pass := fun r φ g h z hz => ?_ }
  · rw [hQ]
    conv_lhs => rw [A.union]
    congr 1
    ext w
    constructor
    · rintro ⟨r, φ, g, z, hz, h, rfl⟩
      exact ⟨r - u, φ, g, z, hz, by rwa [add_sub_cancel], rfl⟩
    · rintro ⟨r, φ, g, z, hz, h, rfl⟩
      exact ⟨u + r, φ, g, z, hz, h, rfl⟩
  · constructor
    · intro t
      have h1 := A.cadlag.1 (u + t)
      refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
      exact ContinuousWithinAt.comp (t := Ioi (u + t)) h1 (by fun_prop) fun v hv => add_lt_add_right (mem_Ioi.1 hv) u
    · intro t
      obtain ⟨l, hl⟩ := A.cadlag.2 (u + t)
      refine ⟨l - s.path u, (hl.comp ?_).sub_const _⟩
      exact tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds,
        Filter.mem_of_superset self_mem_nhdsWithin fun v hv => add_lt_add_right (mem_Iio.1 hv) u⟩
  · obtain ⟨v, h1, h2⟩ := A.low (u + r) (m + s.path u)
    exact ⟨v - u, by linarith, by rw [hp, add_sub_cancel]; linarith⟩
  · rw [A.fibre _ _ (add_lt_add_right h u), hp, hp]
    have h1 : sInf ((s.shift u).path '' Ico t t') = sInf (s.path '' Ico (u + t) (u + t')) - s.path u := by
      have h2 : (s.shift u).path '' Ico t t' = (OrderIso.addRight (-s.path u)) '' (s.path '' Ico (u + t) (u + t')) := by
        rw [← image_const_add_Ico, image_image, image_image]; rfl
      have h3 : BddBelow (s.path '' Ico (u + t) (u + t')) :=
        (isBounded_image_of_isCadlag_of_isCompact A.cadlag isCompact_Icc).bddBelow.mono (image_mono Ico_subset_Icc_self)
      rw [h2, ← OrderIso.map_csInf' _ ((nonempty_Ico.2 (add_lt_add_right h u)).image _) h3]; rfl
    rw [h1]
    constructor
    · rintro ⟨a, b⟩; exact ⟨by rw [a], by rw [b]⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩
  · obtain ⟨a1, a2, a3, a4⟩ := A.mark _ φ g h
    exact ⟨by show Lev.jump (s.shift u).path r < 0; rw [hj]; exact a1, a2, by rw [hj]; exact a3, a4⟩
  · rw [hj] at hz
    rw [A.pass _ φ g h z hz]
    set S := {v | v < u + r ∧ s.path v < s.path (u + r) + z}
    have h1 : {v | v < r ∧ (s.shift u).path v < (s.shift u).path r + z} = (OrderIso.addRight (-u)) '' S := by
      ext v
      simp only [hp, mem_image, OrderIso.addRight_apply]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨u + v, ⟨by linarith, by linarith⟩, by ring⟩
      · rintro ⟨w, ⟨a, b⟩, rfl⟩
        have h9 : u + (w + -u) = w := by ring
        exact ⟨by linarith, by show s.path (u + (w + -u)) - _ < _; rw [h9]; linarith⟩
    have h2 : S.Nonempty := by obtain ⟨v, a, b⟩ := A.low (u + r) (s.path (u + r) + z); exact ⟨v, a, b⟩
    have h3 : BddAbove S := ⟨u + r, fun v hv => hv.1.le⟩
    rw [h1, ← OrderIso.map_csSup' _ h2 h3]
    show Q _ = Q (u + (sSup S + -u))
    congr 1; ring

end MoT.S35S4B
