import MoT.S27OCB
import MoT.S27OCC

/-!
# Piece 27.O2, part D: the glued space (deterministic)

`mem_pts`: a point of the glued space is a point of the closed chain or of a glued filled forest. `key_local`: the coordinate `i` is
locally constant off the closed bead `i`. `before_compact`: what is before a bead is compact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For MoT.Lev MoT.S27F6

variable {γ : ℝ} {s t : Side} {r : RawChain HField} {F : Forests γ} {i j : ℕ} {x : Pos} {w : Sph}

theorem onBank_eq (H : Good γ r) (t : Side) (y : ℝ) : onBank γ r t y = (0, bankVec γ r t y) := by
  obtain ⟨i, hi, -⟩ := H.top t 0
  exact ite_eq_right fun h => by rw [h i] at hi; exact absurd hi (by simp)

theorem att_contour (H : Good γ r) (G : Forest γ s) (v : ℝ≥0) : contourPt γ r G v = att γ r s (contourPt γ bare G v) := by
  rw [contourPt_eq]; unfold contourPt; rw [onBank_eq H]; rfl

theorem att_disk (H : Good γ r) (G : Forest γ s) (v : ℝ≥0) (w : Sph) : diskPt γ r G v w = att γ r s (diskPt γ bare G v w) := by
  rw [diskPt_eq]; unfold diskPt; rw [onBank_eq H]; rfl

/-- A vector of the closed chain as a point. -/
def back (c : ℕ → Sph) : Pos := (0, c, flat)

theorem back_continuous : Continuous back := continuous_const.prodMk (continuous_id.prodMk continuous_const)

theorem bead_back (r : RawChain HField) (i : ℕ) (w : Sph) : beadPt r i w = back (bv r i w) := rfl

theorem mem_pts (H : Good γ r) : x ∈ pts γ r F ↔ (∃ c ∈ Ch r, x = back c) ∨ ∃ s G, F s = some G ∧ ∃ p ∈ filled G, x = att γ r s p := by
  have ho : (origin : Pos) = back (bankVec γ r .left 0) := by rw [vec_start]; rfl
  constructor
  · rintro (rfl | ((⟨i, z, hi, hz, rfl⟩ | ⟨S, hS, rfl⟩) | ⟨s, G, v, hG, rfl⟩) | ⟨s, G, v, z, hG, hv, hz, rfl⟩)
    · exact .inl ⟨_, vec_mem H .left 0, ho⟩
    · exact .inl ⟨_, (chain_iff H).2 (.inl ⟨i, z, hi, hz, rfl⟩), rfl⟩
    · exact .inl ⟨_, (chain_iff H).2 (.inr ⟨S, hS, rfl⟩), rfl⟩
    · exact .inr ⟨s, G, hG, _, S31B4.contour_filled G v, att_contour H G v⟩
    · exact .inr ⟨s, G, hG, _, open_mem hv hz, att_disk H G v _⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨s, G, hG, p, hp, rfl⟩)
    · rcases (chain_iff H).1 hc with ⟨i, z, hi, hz, rfl⟩ | ⟨S, hS, rfl⟩
      · exact .inr (.inl (.inl (.inl ⟨i, z, hi, hz, rfl⟩)))
      · exact .inr (.inl (.inl (.inr ⟨S, hS, rfl⟩)))
    · rcases hp with rfl | ((⟨i, z, hi, -⟩ | ⟨S, hS, -⟩) | ⟨e, G', v, hG', rfl⟩) | ⟨e, G', v, z, hG', hv, hz, rfl⟩
      · left
        show ((0 : ℝ), bankVec γ r s.opp 0, flat) = origin
        rw [vec_start]; rfl
      · exact absurd hi (by simp [bare])
      · obtain ⟨i, hi, -⟩ := hS.2
        exact absurd hi (by simp [bare])
      · by_cases h : e = s
        · subst h
          have : G = G' := by simpa [only] using hG'
          subst this
          exact .inr (.inl (.inr ⟨e, G, v, hG, (att_contour H G v).symm⟩))
        · simp [only, noForest, Function.update_of_ne h] at hG'
      · by_cases h : e = s
        · subst h
          have : G = G' := by simpa [only] using hG'
          subst this
          exact .inr (.inr ⟨e, G, v, z, hG, hv, hz, (att_disk H G v _).symm⟩)
        · simp [only, noForest, Function.update_of_ne h] at hG'

theorem pts_vec (H : Good γ r) (hx : x ∈ pts γ r F) : x.2.1 ∈ Ch r := by
  rcases (mem_pts H).1 hx with ⟨c, hc, rfl⟩ | ⟨s, G, -, p, -, rfl⟩
  · exact hc
  · exact vec_mem H _ _

/-- A point without projections to disks is a point of the closed chain. -/
theorem pts_flat (H : Good γ r) (hx : x ∈ pts γ r F) (h : x.2.2 = flat) : x = back x.2.1 := by
  rcases (mem_pts H).1 hx with ⟨c, -, rfl⟩ | ⟨s, G, -, p, -, rfl⟩
  · rfl
  · exact Prod.ext rfl (Prod.ext rfl h)

/-- All forests which are present are regular. -/
def Regs (F : Forests γ) : Prop := ∀ s G, F s = some G → Reg G

/-- **The coordinate of a bead is locally constant off the closed bead.** -/
theorem key_local (H : Good γ r) (hF : Regs F) (hx : x ∈ pts γ r F) (hi : (r i).isSome) (h : x ≠ beadPt r i (x.2.1 i)) :
    ∀ᶠ x' in 𝓝[pts γ r F] x, x'.2.1 i = x.2.1 i := by
  have hc : Continuous fun x : Pos => x.2.1 := continuous_fst.comp continuous_snd
  by_cases hfl : x.2.2 = flat
  · have h1 : x.2.1 ≠ bv r i (x.2.1 i) := fun e => h (by rw [bead_back, ← e]; exact pts_flat H hx hfl)
    have h2 : Tendsto (fun x : Pos => x.2.1) (𝓝[pts γ r F] x) (𝓝[Ch r] x.2.1) :=
      tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto x).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x' hx' => pts_vec H hx'⟩
    exact h2.eventually (chain_local H (pts_vec H hx) hi h1)
  · obtain ⟨s, G, hG, p, hp, rfl⟩ : ∃ s G, F s = some G ∧ ∃ p ∈ filled G, x = att γ r s p := by
      rcases (mem_pts H).1 hx with ⟨c, -, rfl⟩ | h1
      · exact absurd rfl hfl
      · exact h1
    have hfl : p.2.2 ≠ flat := hfl
    obtain ⟨e₀, v₀, h0⟩ : ∃ e₀ v₀, p.2.2 e₀ v₀ ≠ pole := by
      by_contra hne
      push Not at hne
      exact hfl (funext fun e => funext fun v => hne e v)
    have hR := hF s G hG
    have he₀ : e₀ = s := by
      by_contra hne
      exact h0 (by rw [(filled_coord hR hp).2.2 e₀ hne])
    subst he₀
    have hcoo : Continuous fun x : Pos => x.2.2 e₀ v₀ := (continuous_apply v₀).comp ((continuous_apply e₀).comp (continuous_snd.comp continuous_snd))
    by_contra hne
    obtain ⟨𝒰, h𝒰, hU⟩ : ∃ 𝒰 : Ultrafilter Pos, (𝒰 : Filter Pos) ≤ 𝓝[pts γ r F] (att γ r e₀ p) ∧
        ∀ᶠ q in (𝒰 : Filter Pos), ¬ q.2.1 i = (att γ r e₀ p).2.1 i := by
      have h1 := (frequently_iff_neBot).1 (not_eventually.1 hne)
      exact ⟨Ultrafilter.of _, (Ultrafilter.of_le _).trans inf_le_left, le_principal_iff.1 ((Ultrafilter.of_le _).trans inf_le_right)⟩
    have hp' := h𝒰.trans nhdsWithin_le_nhds
    let f : Pos → Pos := fun q => if hq : ∃ p ∈ filled G, att γ r e₀ p = q then hq.choose else origin
    have hf : ∀ᶠ q in (𝒰 : Filter Pos), f q ∈ filled G ∧ att γ r e₀ (f q) = q := by
      have h1 : ∀ᶠ q : Pos in 𝒰, q ∈ pts γ r F := h𝒰 self_mem_nhdsWithin
      have h2 : ∀ᶠ q : Pos in 𝒰, q.2.2 e₀ v₀ ≠ pole :=
        ((hcoo.tendsto (att γ r e₀ p)).mono_left hp').eventually (isOpen_ne.mem_nhds (show (att γ r e₀ p).2.2 e₀ v₀ ≠ pole from h0))
      filter_upwards [h1, h2] with q a b
      have hq : ∃ p ∈ filled G, att γ r e₀ p = q := by
        rcases (mem_pts H).1 a with ⟨c, -, rfl⟩ | ⟨s', G', hG', p', hp1, rfl⟩
        · exact absurd rfl b
        · have : e₀ = s' := by
            by_contra hne
            exact b (show p'.2.2 e₀ v₀ = pole by rw [(filled_coord (hF s' G' hG') hp1).2.2 e₀ hne])
          subst this
          obtain rfl : G = G' := Option.some.inj (hG.symm.trans hG')
          exact ⟨p', hp1, rfl⟩
      have e : f q = hq.choose := dite_eq_left hq
      rw [e]; exact hq.choose_spec
    have h3 : Tendsto (att γ r e₀) (𝒰.map f) (𝓝 (att γ r e₀ p)) := by
      show Tendsto (att γ r e₀) (Filter.map f 𝒰) _
      rw [tendsto_map'_iff]
      exact Tendsto.congr' (hf.mono fun q hq => hq.2.symm) hp'
    obtain ⟨p', hp1, hp2, hp3⟩ := att_limit H hR (𝒰 := 𝒰.map f) (hf.mono fun q hq => hq.1) h3 (pts_vec H hx).2.2.2
    obtain rfl := att_inj H hR hp1 hp hp3
    have h4 : Tendsto f 𝒰 (𝓝[filled G] p') := tendsto_nhdsWithin_iff.2 ⟨hp2, hf.mono fun q hq => hq.1⟩
    obtain ⟨q, a, b, c⟩ := (hU.and ((h4.eventually (filled_local hR hp hfl)).and hf)).exists
    refine a ?_
    rw [← c.2]
    show bankVec γ r _ (f q).1 i = bankVec γ r _ p'.1 i
    rw [b]

/-! ## What is before a bead is compact -/

theorem before_compact (H : Good γ r) (hF : Regs F) (hi : (r i).isSome) : IsCompact {x | x ∈ pts γ r F ∧ x.2.1 i = pt 0} := by
  have h1 : ∀ s : Side, IsCompact {x | ∃ G, F s = some G ∧ ∃ p ∈ filled G, x = att γ r s p ∧ x.2.1 i = pt 0} := fun s => by
    cases hG : F s with
    | none => convert isCompact_empty; ext x; simp
    | some G =>
      obtain ⟨Y, hY⟩ := eventually_atTop.1 ((vec_end H hi s.opp).eventually (isOpen_ne.mem_nhds zero_ne_pole.symm))
      have hc : Continuous fun p : Pos => bankVec γ r s.opp p.1 i := (continuous_apply i).comp ((vec_continuous H _).comp continuous_fst)
      have h2 := ((filled_stage (hF s G hG) Y).inter_right ((isClosed_singleton (x := pt 0)).preimage hc)).image (att_continuous H s)
      convert h2 using 1
      ext x
      constructor
      · rintro ⟨G', hG', p, hp, rfl, h3⟩
        obtain rfl := Option.some.inj hG'
        refine ⟨p, ⟨⟨hp, not_lt.1 fun h => hY p.1 h.le h3⟩, h3⟩, rfl⟩
      · rintro ⟨p, ⟨⟨hp, -⟩, h3⟩, rfl⟩
        exact ⟨G, rfl, p, hp, rfl, h3⟩
  have h2 := ((chain_before hi).image back_continuous).union ((h1 .left).union (h1 .right))
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨hx, h0⟩
    rcases (mem_pts H).1 hx with ⟨c, hc, rfl⟩ | ⟨s, G, hG, p, hp, rfl⟩
    · exact .inl ⟨c, ⟨hc, h0⟩, rfl⟩
    · cases s
      · exact .inr (.inl ⟨G, hG, p, hp, rfl, h0⟩)
      · exact .inr (.inr ⟨G, hG, p, hp, rfl, h0⟩)
  · rintro (⟨c, ⟨hc, h0⟩, rfl⟩ | ⟨G, hG, p, hp, rfl, h0⟩ | ⟨G, hG, p, hp, rfl, h0⟩)
    · exact ⟨(mem_pts H).2 (.inl ⟨c, hc, rfl⟩), h0⟩
    · exact ⟨(mem_pts H).2 (.inr ⟨_, G, hG, p, hp, rfl⟩), h0⟩
    · exact ⟨(mem_pts H).2 (.inr ⟨_, G, hG, p, hp, rfl⟩), h0⟩

end MoT.S27OC
