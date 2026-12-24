import MoT.S28K1N
import MoT.S28K1A

/-!
# Piece 28.K1, proof, part 14: almost every field

`sec_ae`: the walls of the occupied sector and the next sheet. `real_ae`: for almost every field the reversed projected path is the outward
curve of a path through the lenses, with all the data of `Dat`; hence all clauses for one curve hold (`ConeCut`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped Real

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib MoT.For
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N40_3Fin IGBlueprint.Lib.N40_4Fin
open IGBlueprint.Lib.N74_3Fin (prs prj)
open IGBlueprint.Lib.N77_1Fin (curveAt)

variable {K : ℝ} {p : Seed}

/-- The right wall (`lnA`) and the left wall (`lnC`) in the logarithmic plane. -/
def lnA (p : Seed) (h : PlaneField) : Passage := (wallLines p (sectorWalls p h)).1
def lnC (p : Seed) (h : PlaneField) : Passage := (wallLines p (sectorWalls p h)).2

theorem next_eq (hp : p.sector K) : ∀ᵐ h ∂wpField p.r, wl p (π/2 + p.r / p.σ) h.rep = deck 1 ∘ wl p (π/2) h.rep := by
  obtain ⟨hσ, -⟩ := sigma_facts hp
  filter_upwards [ae_origin_line hp (π/2), ae_fine_origin hp (π/2 + p.r / p.σ)] with h a1 a2
  rw [wl_eq a2, wl_eq a1.1, originRay_add hσ, (a1.2 1).1]
  funext t
  rw [N29_1.tipLog_addIndex]; simp [IGBlueprint.deck]

/-- **The two walls and the next sheet.** In the middle case `r = πσ` the upper wall is the lower wall on the next sheet. -/
theorem sec_ae (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, Sec (lnA p x.rep) (lnC p x.rep) ∧
    (π * p.σ < p.r → Str (lnC p x.rep) ((lnA p x.rep).translate 1)) ∧ (p.r = π * p.σ → (lnC p x.rep).pos = deck 1 ∘ (lnA p x.rep).pos) := by
  have hk := N40_2Rep.sector_q_lt hp
  have hg := hp.2.2.1
  obtain ⟨hσ, hr⟩ := sigma_facts hp
  have hπ := Real.pi_pos
  rcases hr.eq_or_lt with e | hlt
  · have e1 : p.r / p.σ = π := by rw [← e, mul_div_cancel_right₀ _ hσ.ne']
    filter_upwards [N48_6Fin.str_ae hp, next_eq hp] with x a1 a2
    have a3 : (lnC p x.rep).pos = deck 1 ∘ (lnA p x.rep).pos := by
      rw [e1, show π/2 + π = 3*π/2 by ring] at a2; exact a2
    exact ⟨⟨a1, .inr ⟨OrderIso.refl ℝ, a3⟩⟩, fun h => absurd h (by rw [e]; exact lt_irrefl _), fun _ => a3⟩
  · have e1 : π < p.r / p.σ := (lt_div_iff₀ hσ).2 hlt
    filter_upwards [N48_6Fin.str_ae hp, next_eq hp, N40_4Fin.wall_off hg hk (α := 3*π/2) (β := π/2 + p.r / p.σ) ⟨by linarith, by linarith⟩]
      with x a1 a2 a3
    rw [a2] at a3
    have h : Str (lnC p x.rep) ((lnA p x.rep).translate 1) :=
      ⟨a1.lc, N77_2Fin.proper_deck a1.la 1, a1.h2, N77_2Fin.below_trans a1.la a1.lc a1.h1 1, a3.1, a3.2⟩
    exact ⟨⟨a1, .inl h⟩, fun _ => h, fun h => absurd h hlt.ne'⟩

/-- The lenses of the sector with their chords. -/
structure Rlz (K : ℝ) (p : Seed) (x : WPField p.r) (T : Set Lens) (φ : Lens → ℝ → ℝ) (S : ℝ → ℂ) (e i ec ic ea ia : ℝ → ℝ) : Prop where
  dat : Dat (lnA p x.rep) (lnC p x.rep) T (crd K p x.rep) φ S e i ec ic ea ia
  occ : ∀ l ∈ T, l.occupied p (sectorWalls p x.rep) ∧ l.scaled
  path : prj K p x = (strip S).map expPacked

/-- **Almost every field.** -/
theorem real_ae (hK : narrow K) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∃ T φ S e i ec ic ea ia, Rlz K p x T φ S e i ec ic ea ia := by
  filter_upwards [sec_ae hp, N48_6Fin.realStep K p hK hp, N53_4Fin.chordStep K p hK hp] with x a1 a2 a3
  obtain ⟨T, hT, hF⟩ := a2.fam hK
  obtain ⟨φ, S, H⟩ := N48_6Fin.pathStep _ _ T _ hF
  have hg : ∀ l ∈ T, Grw (crd K p x.rep l) := fun l hl v₀ v₁ h0 h h1 => by
    have h2 := a3 0 l
    simp only [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at h2
    obtain ⟨v, hv, hvh⟩ := (h2 (hT l hl).1 (hT l hl).2).1.grow v₀ v₁ h0 h h1
    exact ⟨v, hv, hvh.1⟩
  obtain ⟨e, i, ec, ic, ea, ia, D⟩ := exists_dat (a := lnA p x.rep) (c := lnC p x.rep) H a1.1 hg
  refine ⟨T, φ, S, e, i, ec, ic, ea, ia, D, hT, ?_⟩
  have h1 := concat_of a2.shape H hT
  unfold prj conicalPath
  rw [ite_eq_left hK.2]
  exact congrArg (fun c : Curve => c.map expPacked) (h1.2 _ (Classical.epsilon_spec (p := concatenates K p x.rep) ⟨_, h1.1⟩))

theorem prs_eq (x : WPField p.r) : prs p x = (pj (lnA p x.rep), pj (lnC p x.rep)) := rfl

/-- The outward curve of the field. -/
def eta (K : ℝ) (p : Seed) (x : WPField p.r) : Curve := (prj K p x).rev

theorem Rlz.eta_eq {x : WPField p.r} {T : Set Lens} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {e i ec ic ea ia : ℝ → ℝ} (R : Rlz K p x T φ S e i ec ic ea ia) :
    eta K p x = out S := congrArg Curve.rev R.path

end MoT.S28K1
