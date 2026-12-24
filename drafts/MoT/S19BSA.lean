import MoT.Pf.S19_N5
import MoT.S19BSC
import MoT.Pf.S19_N5ro
import MoT.SkBDef

/-!
# S19BSA: the increment from the start of the half, for every list of the half

`list_reading`: on the canonical space, one Borel function `H` of the decorated bead and the local time, and for every list `r` of the half, every
block in it and almost every time in the block: the lengths of the earlier banks are finite and the increment from `a` is `H` minus these lengths.
The function is the one of `core_free` (part C). There the earlier banks are read from one measurable list `R`, with the bank length of the bead class;
`dilate_list` and `S19.n19_5_reading` compare them with those of an arbitrary list, `Pf.S19_N5ro.n19_5_banko` gives that they are finite.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19BS

open MoT MoT.Sfc MoT.Anc MoT.S19 MoT.Pf.S19_N5e MoT.Pf.S19_N5f MoT.Pf.S19_N5g MoT.Pf.S19_N5h MoT.Pf.S19_N5

/-- The point at infinity is in no component of a half. -/
lemma pole_notMem {c : Contour} {a : ℝ} {e : Side} {V : Region} (hV : IsComp (onSphere (win (halfImage c a e))) V) : pole ∉ V := by
  obtain ⟨w0, -, hw0⟩ := hV
  intro hmem
  rw [hw0] at hmem
  obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hmem
  exact OnePoint.coe_ne_infty w hw

/-- A list of the half can be dilated so that its earlier banks have the bank lengths of the bead classes. -/
lemma dilate_list {γ : ℝ} {h : PlaneField} {η : Contour} {a : ℝ} {e : Side} {r : RawChain (Dec hWin 1)} (hr : IsHalf γ h η a e r) (s : Side)
    (hgood : ∀ n l q, r n = some (l, q) → Good γ s q) :
    ∃ (T : ℕ → ℝ) (r' : RawChain (Dec hWin 1)), IsHalf γ h η a e r' ∧ (∀ n l q, r n = some (l, q) → r' n = some (l, dil γ (T n) q)) ∧
      ∀ n, prefixLen γ (forget r') s n = before γ (beadBank γ s) r n := by
  have hT : ∀ m, ∃ t : ℝ, ∀ x, r m = some x → bankTotal γ (dil γ t x.2).1 s = beadBank γ s (DBead.mk γ x.2) := by
    intro m
    cases hm : r m with
    | none => exact ⟨0, fun x hx => by simp at hx⟩
    | some x =>
      obtain ⟨t, ht⟩ := Eventually.exists (hgood m x.1 x.2 hm)
      refine ⟨t, fun y hy => ?_⟩
      rw [Option.some.injEq] at hy
      rw [← hy]
      exact ht
  choose T hT using hT
  set r' : RawChain (Dec hWin 1) := fun m => (r m).map fun x => (x.1, mulDec γ (Real.exp (T m) : ℂ) x.2) with hr'
  refine ⟨T, r', MoT.Pf.S19_N5d.isHalf_mulDec hr (fun m => Real.exp (T m)) fun m => Real.exp_pos _, ?_, ?_⟩
  · intro n l q hn
    simp only [hr', hn, Option.map_some]
    rfl
  · have hforget : ∀ m, forget r' m = (r m).map fun x => (x.1, (dil γ (T m) x.2).1) := by
      intro m
      show ((r' m).map fun p => (p.1, p.2.1)) = _
      simp only [hr']
      cases r m <;> rfl
    have hlabf : ∀ m, lab (forget r') m = lab r m := by
      intro m
      unfold lab
      rw [hforget]
      cases r m <;> rfl
    intro n
    refine tsum_congr fun j => ?_
    rw [hlabf, hlabf]
    unfold fieldAt
    rw [hforget]
    cases hj : r j with
    | none => simp
    | some x => simp [hT j x hj]

/-- A chart of a block and its filling have a parameter at every point of the block. -/
lemma exists_param {γ : ℝ} {h : PlaneField} {A : Curve} {V : Region} {p : Dec hWin 1} (hp : IsBlock γ h A V p) :
    ∃ f : SphereMap, BlockChart A V f (p.2 0) ∧ ∀ w ∈ V, ∃ u ∈ unitInterval, (p.2 0).run u ∈ half ∧ f ((p.2 0).run u) = w := by
  obtain ⟨f, x, y, hf, -, h1, h2, h3, h4⟩ := hp
  refine ⟨f, ⟨⟨x, y, hf⟩, h1, h2, h3, h4⟩, fun w hw => ?_⟩
  obtain ⟨z, hz, hzw⟩ := hf.1.1.2.2.1.surjOn hw
  have hzt : z ∈ (p.2 0).trace := h3 ▸ subset_closure hz
  obtain ⟨u, hu, rfl⟩ := hzt
  exact ⟨u, hu, hz, hzw⟩

/-- **The increments from the start of the half, on the canonical space, for every list.** -/
theorem list_reading (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hC0 : Coupled γ (m0 γ) hZ ξZ) :
    ∃ H : Side → Side → DBead γ 1 × ℝ → ℝ, (∀ e i, Measurable (H e i)) ∧
      ∀ (a : ℝ) (e : Side), ∀ᵐ z ∂m0 γ, let η := quantumCurve γ (hZ z) (ξZ z)
        (∃ r, IsHalf γ (hZ z) η a e r) ∧
        ∀ r, IsHalf γ (hZ z) η a e r → ∀ n l p V, r n = some (l, p) → IsComp (onSphere (win (halfImage η a e))) V →
          l = (outward η a e).firstIn V → IsBlock γ (hZ z) (outward η a e) V p →
          ∀ᵐ v : ℝ, 0 < v → pt (η.η (a + e.sign * v)) ∈ V → ∀ i,
            prefixLen γ (forget r) (e.select i.opp i) n < ⊤ ∧
            increment γ (hZ z) η i a (a + e.sign * v) =
              H e i (DBead.mk γ p, filledIn γ (hZ z) η a e V v) - (prefixLen γ (forget r) (e.select i.opp i) n).toReal := by
  obtain ⟨zm, H, hzi, hHm, hH⟩ := core_free γ hγ hC0
  obtain ⟨F, hF⟩ := MoT.S19.n19_5_reading γ hγ
  refine ⟨H, hHm, fun a e => ?_⟩
  obtain ⟨R, hgood, hR⟩ := hH a e
  filter_upwards [hR, hzi a, clock_props γ hγ (m0 γ) hZ ξZ hC0, (hF (m0 γ) hZ ξZ hC0 a e).2,
    MoT.Pf.S19_N5ro.n19_5_banko γ hγ (m0 γ) hZ ξZ hC0 a e, hgood] with z hz hzz hclock hread hbank hg
  intro η
  obtain ⟨hhalf, hgeo, hreadR⟩ := hz
  refine ⟨⟨R z, hhalf⟩, fun r hr n l p V hn hV hl hp => ?_⟩
  obtain ⟨hpr, hsu, hbl⟩ := hclock
  have hpole := pole_notMem hV
  -- the entry of `R` with the block `V`
  obtain ⟨U, h1, h2⟩ := id hhalf
  obtain ⟨m, ⟨hsome, hUm⟩, -⟩ := h2 V hV
  obtain ⟨⟨l', q'⟩, hm⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hcomp, hl', hblk⟩ := h1 m l' q' hm
  rw [hUm] at hcomp hl' hblk
  have hmk : DBead.mk γ p = DBead.mk γ q' := Quot.sound
    (MoT.Pf.S19_N19_U.isBlock_sameDisk hpole
      (MoT.Pf.S19_N19_U.enters_inBlock hpr hsu hbl a e (MoT.Pf.S19_N19_U.trace_inBlock hp)) hp hblk)
  have hv := hgeo m l' q' V hm hcomp hl' hblk
  have hzq : ∀ᵐ v : ℝ, ∀ i, coord i (zm a (z, a + e.sign * v)) - coord i (zm a (z, a)) =
      increment γ (hZ z) η i a (a + e.sign * v) := (qmp_side a e).ae hzz
  set S := (before γ (beadArea γ) (R z) m).toReal with hS
  obtain ⟨f, hfb, hpar⟩ := exists_param hp
  have hside : ∀ i : Side, ∀ᵐ v : ℝ, 0 < v → pt (η.η (a + e.sign * v)) ∈ V →
      prefixLen γ (forget r) (e.select i.opp i) n < ⊤ ∧
      increment γ (hZ z) η i a (a + e.sign * v) =
        H e i (DBead.mk γ p, filledIn γ (hZ z) η a e V v) - (prefixLen γ (forget r) (e.select i.opp i) n).toReal := by
    intro i
    obtain ⟨T, r', hr', hrn, hpre⟩ := dilate_list hhalf (e.select i.opp i) fun n l q hq => hg n l q hq _
    have hrd' := hread r' hr' m l' (dil γ (T m) q') V (hrn m l' q' hm) hV hl'
      (MoT.Pf.S19_N5d.isBlock_mulDec hpole hblk (Real.exp_pos _)) i
    rw [mk_dil, hpre, ← hmk] at hrd'
    have hshift : ∀ᵐ v : ℝ, 0 < v - S → ENNReal.ofReal (v - S) < beadArea γ (DBead.mk γ q') →
        Dfun γ a e i (zm a) z (R z) m (v - S) = H e i (DBead.mk γ q', v - S) :=
      (measurePreserving_sub_right volume S).quasiMeasurePreserving.ae (hreadR m l' q' hm i)
    filter_upwards [hread r hr n l p V hn hV hl hp i, hrd', hzq, hshift,
      hbank r hr n l p V hn hV hl f (p.2 0) hfb i] with v e1 e2 e3 e4 e5 hv0 hvV
    obtain ⟨u, hu, hz, hfz⟩ := hpar _ hvV
    refine ⟨lt_top_iff_ne_top.2 (e5 hv0 hvV u hu _ hz rfl hfz).2.1, ?_⟩
    obtain ⟨hfill, hw0, hw⟩ := hv v ⟨hv0, hvV⟩
    have h1 := e1 hv0 hvV
    have h2 := e2 hv0 hvV
    have h4 := e4 hw0 hw
    rw [← hfill, ← hmk] at h4
    unfold Dfun at h4
    rw [← hS, hfill, add_sub_cancel, e3 i] at h4
    rw [hfill] at h1 h2 ⊢
    linarith
  filter_upwards [hside .left, hside .right] with v h1 h2 hv0 hvV i
  cases i
  · exact h1 hv0 hvV
  · exact h2 hv0 hvV

end MoT.S19BS
