import MoT.S22G9A

/-!
# 22.G6c, part B: the ends of the support interval

Deterministic. The reflected centred map `G` of a Loewner hull `A` takes the real points off the closure of `A` on each side onto the open half-line beyond
the end of the support interval (22.G1, `hull_exterior`, moved by the driver).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal ComplexConjugate
open QuantumZipper (fwdHull fwdMap)

namespace MoT.S22G6C

/-- The end of the interval `[α, β]` on the side `i`, as a distance from `0` (it may be negative). -/
def endOf (α β : ℝ) (i : Side) : ℝ := i.select (-α) β

theorem endOf_left (α β : ℝ) : endOf α β .left = -α := by simp [endOf, Side.select]

theorem endOf_right (α β : ℝ) : endOf α β .right = β := by simp [endOf, Side.select]

/-- **The real points beyond the hull.** -/
theorem support_ends {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 < t) :
    ∃ (α β : ℝ) (G : ℂ → ℂ), Sk22.IsSupport (fwdHull W t) (fwdMap W t) α β ∧ EqOn G (fwdMap W t) (QuantumZipper.H \ fwdHull W t) ∧
      (∀ x : ℝ, (x : ℂ) ∉ closure (fwdHull W t) → ContinuousAt G x ∧ (G x).im = 0) ∧
      ∀ i : Side, (fun y : ℝ => i.sign * (G ((i.sign * y : ℝ) : ℂ)).re) '' {y | 0 < y ∧ ((i.sign * y : ℝ) : ℂ) ∉ closure (fwdHull W t)} =
        Ioi (endOf α β i) := by
  obtain ⟨hA, hc, h0, hg, -⟩ := Pf.S22_G1l.loewner_hull hW hW0 ht
  obtain ⟨α, β, G, h1, h2, -, -, h5, h6, h7, h8, h9, -⟩ := Pf.S22_G1h.hull_exterior hA hc h0 hg
  set A := fwdHull W t with hAdef
  set K : Set ℂ := closure A ∪ conj '' closure A with hK
  have hKo : IsOpen Kᶜ := by
    refine (isClosed_closure.union ?_).isOpen_compl
    exact Complex.conjCLE.toHomeomorph.isClosedMap _ isClosed_closure
  have hreal : ∀ x : ℝ, (x : ℂ) ∉ closure A → (x : ℂ) ∈ Kᶜ := by
    rintro x hx (h | ⟨w, hw, e⟩)
    · exact hx h
    · have : w = (x : ℂ) := by rw [← Complex.conj_conj w, e, Complex.conj_ofReal]
      exact hx (this ▸ hw)
  have hsup : Sk22.IsSupport A (fun z => fwdMap W t z + W t) α β := ⟨h1.trans h2, G, h5, h6, h7, h8⟩
  have hsup' : Sk22.IsSupport A (fwdMap W t) (α + -W t) (β + -W t) := by
    have h := S22G9.IsSupport.add hsup (-W t)
    have e : (fun z => (fwdMap W t z + (W t : ℂ)) + ((-W t : ℝ) : ℂ)) = fwdMap W t := by
      funext z; push_cast; ring
    rwa [e] at h
  -- the image on the right and on the left
  have hR : ∀ v : ℝ, β < v → ∃ x : ℝ, 0 < x ∧ (x : ℂ) ∉ closure A ∧ G x = v := by
    intro v hv
    have hv' : (v : ℂ) ∈ (((↑) : ℝ → ℂ) '' Icc α β)ᶜ := by
      rintro ⟨r, hr, e⟩
      rw [Complex.ofReal_inj.1 e] at hr
      exact absurd hr.2 (not_le.2 hv)
    obtain ⟨z, hz, e⟩ := h7.surjOn hv'
    have hz' : conj z ∈ Kᶜ := by
      rintro (h | ⟨w, hw, e'⟩)
      · exact hz (Or.inr ⟨_, h, Complex.conj_conj z⟩)
      · exact hz (Or.inl ((starRingEnd ℂ).injective e' ▸ hw))
    have hcz : conj z = z := h7.injOn hz' hz (by rw [h8 z hz, e, Complex.conj_ofReal])
    obtain ⟨x, hx⟩ : ∃ x : ℝ, (x : ℂ) = z := Complex.conj_eq_iff_real.1 hcz |>.imp fun _ h => h.symm
    subst hx
    have hxA : (x : ℂ) ∉ closure A := fun h => hz (Or.inl h)
    refine ⟨x, ?_, hxA, e⟩
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with h | h
    · subst h; exact hxA (by simpa using h0)
    · have := (h9 x hxA).2.2 h
      rw [e, Complex.ofReal_re] at this
      linarith
  have hL : ∀ v : ℝ, v < α → ∃ x : ℝ, x < 0 ∧ (x : ℂ) ∉ closure A ∧ G x = v := by
    intro v hv
    have hv' : (v : ℂ) ∈ (((↑) : ℝ → ℂ) '' Icc α β)ᶜ := by
      rintro ⟨r, hr, e⟩
      rw [Complex.ofReal_inj.1 e] at hr
      exact absurd hr.1 (not_le.2 hv)
    obtain ⟨z, hz, e⟩ := h7.surjOn hv'
    have hz' : conj z ∈ Kᶜ := by
      rintro (h | ⟨w, hw, e'⟩)
      · exact hz (Or.inr ⟨_, h, Complex.conj_conj z⟩)
      · exact hz (Or.inl ((starRingEnd ℂ).injective e' ▸ hw))
    have hcz : conj z = z := h7.injOn hz' hz (by rw [h8 z hz, e, Complex.conj_ofReal])
    obtain ⟨x, hx⟩ : ∃ x : ℝ, (x : ℂ) = z := Complex.conj_eq_iff_real.1 hcz |>.imp fun _ h => h.symm
    subst hx
    have hxA : (x : ℂ) ∉ closure A := fun h => hz (Or.inl h)
    refine ⟨x, ?_, hxA, e⟩
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with h | h
    · subst h; exact hxA (by simpa using h0)
    · have := (h9 x hxA).2.1 h
      rw [e, Complex.ofReal_re] at this
      linarith
  refine ⟨α + -W t, β + -W t, fun z => G z + ((-W t : ℝ) : ℂ), hsup', fun z hz => ?_, fun x hx => ⟨?_, ?_⟩, ?_⟩
  · show G z + _ = _
    rw [h5 hz]; push_cast; ring
  · exact ((h6.continuousOn.continuousAt (hKo.mem_nhds (hreal x hx)))).add continuousAt_const
  · rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact (h9 x hx).1
  · intro i
    ext v
    cases i
    · simp only [Side.sign, endOf_left, mem_image, mem_ofPred_eq, mem_Ioi]
      constructor
      · rintro ⟨y, ⟨hy, hyA⟩, rfl⟩
        have := (h9 _ hyA).2.2 (by linarith)
        rw [Complex.add_re, Complex.ofReal_re]; linarith
      · intro hv
        obtain ⟨x, hx, hxA, e⟩ := hL (-v + W t) (by linarith)
        refine ⟨-x, ⟨by linarith, by simpa using hxA⟩, ?_⟩
        rw [show (-1 : ℝ) * -x = x by ring, e, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]; ring
    · simp only [Side.sign, endOf_right, mem_image, mem_ofPred_eq, mem_Ioi]
      constructor
      · rintro ⟨y, ⟨hy, hyA⟩, rfl⟩
        have := (h9 _ hyA).2.1 (by linarith)
        rw [Complex.add_re, Complex.ofReal_re]; linarith
      · intro hv
        obtain ⟨x, hx, hxA, e⟩ := hR (v + W t) (by linarith)
        refine ⟨x, ⟨hx, by simpa using hxA⟩, ?_⟩
        rw [show (1 : ℝ) * x = x by ring, e, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]; ring

end MoT.S22G6C
