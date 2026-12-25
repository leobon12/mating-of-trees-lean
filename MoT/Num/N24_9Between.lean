import MoT.Num.N24_9Samples

/-!
# 24.9: the seeds between two seeds, and the image

`between_iff`: in the two samples of `rel` the same seeds are visited between the two given ones, since the difference of the two indices is the same. `Smp.img_eq`: the image between two visits is the
closure of these seeds. `Smp.fill_img`: the same image for the filling in the chart. `image_same`: so the images in the two samples are equal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Loaded)
open IGBlueprint.Lib.N68_3Fin (Idx)
open IGBlueprint.Lib.N59_2 (mobiusSphere_pt)
open QuantumZipper.CA (realMobius)

namespace MoT.Num.N24_9

open MoT.Num.N24_8

variable {Φ Φ' : SphereMap} {Ψ Ψ' : ℂ → ℂ} {β β' : ℂ → ℝ} {k k' : ℝ} {V : Set ℂ} {C : Set Sample} {K : ℝ} {u u' : ℕ → ℂ} {g g' : HField} {i j : ℕ}
  {G : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
  {Q : N62_4.DiskRadii → (ℕ → ℝ) × Curve → Curve} {R : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}

/-- The seed `l` is visited strictly between the seeds `i` and `j`. -/
def Btw (K : ℝ) (u : ℕ → ℂ) (g : HField) (i j l : ℕ) : Prop := tm K (u l) g ∈ Ioo (min (tm K (u i) g) (tm K (u j) g)) (max (tm K (u i) g) (tm K (u j) g))

/-- The index says which seed is visited first. -/
theorem Smp.ind (h : Smp K u g) {l i : ℕ} (hl : l ≠ i) : Idx K .bare g (u l) (u i) (if tm K (u l) g < tm K (u i) g then 1 else 0) := by
  split_ifs with h1
  · exact h.early l i h1
  · exact h.late l i ((h.tm_ne hl).lt_or_gt.resolve_left h1)

/-- A seed is visited between two others if its two indices are different. -/
theorem Smp.btw_iff (h : Smp K u g) {l : ℕ} (hi : l ≠ i) (hj : l ≠ j) :
    Btw K u g i j l ↔ (if tm K (u l) g < tm K (u i) g then (1 : ℤ) else 0) - (if tm K (u l) g < tm K (u j) g then 1 else 0) ≠ 0 := by
  have n1 := h.tm_ne hi
  have n2 := h.tm_ne hj
  unfold Btw
  rw [mem_Ioo, min_lt_iff, lt_max_iff]
  rcases n1.lt_or_gt with a | a <;> rcases n2.lt_or_gt with b | b <;> simp [a, b, a.not_gt, b.not_gt]

/-- **The same seeds are between the two seeds.** -/
theorem between_iff (hv : Vw Φ Ψ β k) (hv' : Vw Φ' Ψ' β' k) (hV : RoundCap V) (hp : Φ pole ∉ pt '' V) (hp' : Φ' pole ∉ pt '' V)
    (W : Whole C K u g) (W' : Whole C K u' g') (hk : flowing (dual K)) (hL : Loaded (dual K) C G Q R) (hζ : ∀ l, Φ (pt (u l)) = Φ' (pt (u' l)))
    (hJ : Φ '' ((plainFill K g).run '' uIcc (tm K (u i) g) (tm K (u j) g)) ⊆ pt '' V)
    (hi : ∀ s, ((stoppedArm K .bare (u i) g s).map Φ).through (pt '' V)ᶜ = ((stoppedArm K .bare (u' i) g' s).map Φ').through (pt '' V)ᶜ)
    (hj : ∀ s, ((stoppedArm K .bare (u j) g s).map Φ).through (pt '' V)ᶜ = ((stoppedArm K .bare (u' j) g' s).map Φ').through (pt '' V)ᶜ) {l : ℕ} (li : l ≠ i) (lj : l ≠ j) :
    Btw K u g i j l ↔ Btw K u' g' i j l := by
  obtain ⟨a, b, c, d, hdet, hm⟩ := mob_of hv' hv
  have hcm := N59_2.mobiusSphere_bijOn_closure hdet
  have cu : ∀ l, pt (u l) ∈ closure half := fun l => subset_closure ⟨_, W.smp.up l, rfl⟩
  have cu' : ∀ l, pt (u' l) ∈ closure half := fun l => subset_closure ⟨_, W'.smp.up l, rfl⟩
  have hu : u' l = realMobius a b c d (u l) := by
    have h1 := hv'.inj (cu' l) (hcm.mapsTo (cu l)) ((hζ l).symm.trans (hm _ (cu l)))
    rw [mobiusSphere_pt hdet (QuantumZipper.CA.realMobius_denom_ne_zero hdet (W.smp.up l))] at h1
    exact OnePoint.coe_injective h1
  have T := fun s => rel (s := s) hv hv' hV hp hp' hdet hm W W' hk hL hJ (hi s) (hj s)
  have E := fun {q : ℕ} (hq : l ≠ q) (s : Side) => turn_exists (W.smp.npole q s) (W.smp.off l q hq s)
  have E' := fun {q : ℕ} (hq : l ≠ q) (s : Side) => turn_exists (W'.smp.npole q s) (W'.smp.off l q hq s)
  choose x hx using E li
  choose y hy using E lj
  choose x' hx' using E' li
  choose y' hy' using E' lj
  have i1 := W.smp.index (W.smp.up l) (W.smp.ind li) hx
  have i2 := W.smp.index (W.smp.up l) (W.smp.ind lj) hy
  have i3 := W'.smp.index (W'.smp.up l) (W'.smp.ind li) hx'
  have i4 := W'.smp.index (W'.smp.up l) (W'.smp.ind lj) hy'
  have key := fun s => colour hdet (W.smp.up l) (T s) (W.smp.sub i s) (W.smp.sub j s) (W.smp.npole i s) (W.smp.npole j s) (W'.smp.npole i s) (W.smp.off l i li s) (W.smp.off l j lj s)
    (hu ▸ W'.smp.off l i li s) (hx s) (hy s) (hu ▸ hx' s) (hu ▸ hy' s)
  have k1 := key .right
  have k2 := key .left
  rw [W.smp.start, W.smp.start, ← hu] at k1 k2
  rw [W.smp.btw_iff li lj, W'.smp.btw_iff li lj]
  set n1 : ℤ := if tm K (u l) g < tm K (u i) g then 1 else 0
  set n2 : ℤ := if tm K (u l) g < tm K (u j) g then 1 else 0
  set n3 : ℤ := if tm K (u' l) g' < tm K (u' i) g' then 1 else 0
  set n4 : ℤ := if tm K (u' l) g' < tm K (u' j) g' then 1 else 0
  have h0 : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have h1 : ((n1 - n2 : ℤ) : ℝ) * fullTurn = ((n3 - n4 : ℤ) : ℝ) * fullTurn := by push_cast; linarith
  have h2 : n1 - n2 = n3 - n4 := by exact_mod_cast mul_right_cancel₀ h0 h1
  rw [h2]

/-- **The image is the closure of the seeds between.** -/
theorem Smp.img_eq (h : Smp K u g) (hc : ContinuousOn Φ (closure half)) (hij : i ≠ j) :
    Φ '' ((plainFill K g).run '' uIcc (tm K (u i) g) (tm K (u j) g)) = closure ((fun l => Φ (pt (u l))) '' {l | Btw K u g i j l}) := by
  set A := plainFill K g with hA
  have ho : min (tm K (u i) g) (tm K (u j) g) < max (tm K (u i) g) (tm K (u j) g) := min_lt_max.2 (h.tm_ne hij)
  have hI : uIcc (tm K (u i) g) (tm K (u j) g) ⊆ Icc 0 1 := uIcc_subset_Icc (Smp.tm_mem i) (Smp.tm_mem j)
  have hF : ContinuousOn (Φ ∘ A.run) (Icc 0 1) := hc.comp (N17_2Window.continuous_run A).continuousOn fun t ht => by
    rw [← h.shape.2.2.2.1]; exact mem_image_of_mem _ ht
  have e : (fun l => Φ (pt (u l))) '' {l | Btw K u g i j l} = (Φ ∘ A.run) '' ((fun l => tm K (u l) g) '' {l | Btw K u g i j l}) := by
    rw [image_image]; refine image_congr fun l _ => ?_
    show _ = Φ (A.run (tm K (u l) g)); rw [h.tm_run]
  rw [← image_comp, e]
  refine Subset.antisymm ?_ (closure_minimal (image_mono ?_) (isCompact_uIcc.image_of_continuousOn (hF.mono hI)).isClosed)
  · have h1 : uIcc (tm K (u i) g) (tm K (u j) g) ⊆ closure ((fun l => tm K (u l) g) '' {l | Btw K u g i j l}) := by
      show Icc _ _ ⊆ _
      rw [← closure_Ioo ho.ne]
      refine closure_minimal (fun x hx => ?_) isClosed_closure
      have h2 := isOpen_Ioo.inter_closure ⟨hx, h.dense.2 (hI (Ioo_subset_Icc_self hx))⟩
      refine closure_mono ?_ h2
      rintro _ ⟨h3, l, rfl⟩; exact ⟨l, h3, rfl⟩
    have h2 : closure ((fun l => tm K (u l) g) '' {l | Btw K u g i j l}) ⊆ Icc 0 1 := closure_minimal (by rintro _ ⟨l, -, rfl⟩; exact Smp.tm_mem l) isClosed_Icc
    exact (image_mono h1).trans (hF.mono h2).image_closure
  · rintro _ ⟨l, hl, rfl⟩; exact Ioo_subset_Icc_self hl

/-- **The image for the filling in the chart.** -/
theorem Smp.fill_img (h : Smp K u g) (hc : ContinuousOn Φ (closure half)) (hi : InjOn Φ (closure half)) (i j : ℕ) :
    ((plainFill K g).map Φ).run '' uIcc (((plainFill K g).map Φ).firstTime {Φ (pt (u i))}) (((plainFill K g).map Φ).firstTime {Φ (pt (u j))}) =
      Φ '' ((plainFill K g).run '' uIcc (tm K (u i) g) (tm K (u j) g)) := by
  set A := plainFill K g with hA
  have ht : A.trace = closure half := h.shape.2.2.2.1
  have hlen : 0 < N1_1.Lc A := N11_4Shb.lc_pos ⟨A.run 0, mem_image_of_mem _ (by simp), A.run 1, mem_image_of_mem _ (by simp), fun e =>
    OnePoint.coe_ne_infty (0 : ℂ) ((show A.run 0 = pt 0 from h.shape.1).symm.trans (e.trans (show A.run 1 = pole from h.shape.2.1)))⟩
  obtain ⟨κ, P, st⟩ := pic_inj hlen (hc.mono ht.subset) (hi.mono ht.subset)
  have inv : ∀ y ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, κ x = y := fun y hy => intermediate_value_Icc zero_le_one P.cts (by rwa [P.zero, P.one])
  have mem : ∀ t ∈ Icc (0 : ℝ) 1, κ t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨P.zero ▸ P.mono ⟨le_rfl, zero_le_one⟩ ht ht.1, P.one ▸ P.mono ht ⟨zero_le_one, le_rfl⟩ ht.2⟩
  have mA : ∀ t ∈ Icc (0 : ℝ) 1, A.run t ∈ closure half := fun t h => ht ▸ mem_image_of_mem _ h
  have ft : ∀ l, (A.map Φ).firstTime {Φ (pt (u l))} = κ (tm K (u l) g) := fun l => by
    have h1 : {t ∈ unitInterval | (A.map Φ).run t ∈ ({Φ (pt (u l))} : Set Sph)} = {κ (tm K (u l) g)} := by
      ext t; constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨x, hx, rfl⟩ := inv t h1
        rw [P.run x hx] at h2
        have h3 := hi (mA x hx) (subset_closure ⟨_, h.up l, rfl⟩) h2
        exact congrArg κ (N44_1Fin.Cod.visit_only h.dense hx h3)
      · rintro rfl
        exact ⟨mem _ (Smp.tm_mem l), by rw [P.run _ (Smp.tm_mem l), h.tm_run]; rfl⟩
    unfold Curve.firstTime
    rw [h1, csInf_pair]; exact min_eq_right (mem _ (Smp.tm_mem l)).2
  rw [ft, ft]
  have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → (A.map Φ).run '' Icc (κ a) (κ b) = Φ '' (A.run '' Icc a b) := fun a ha b hb hab => by
    rw [image_image]; ext y; constructor
    · rintro ⟨t, h1, rfl⟩
      obtain ⟨x, hx, rfl⟩ := inv t ⟨(mem a ha).1.trans h1.1, h1.2.trans (mem b hb).2⟩
      exact ⟨x, ⟨(st.le_iff_le ha hx).1 h1.1, (st.le_iff_le hx hb).1 h1.2⟩, (P.run x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
      exact ⟨κ x, ⟨P.mono ha hx1 hx.1, P.mono hx1 hb hx.2⟩, P.run x hx1⟩
  have m1 := Smp.tm_mem (K := K) (u := u) (g := g) i
  have m2 := Smp.tm_mem (K := K) (u := u) (g := g) j
  rcases le_total (tm K (u i) g) (tm K (u j) g) with h1 | h1
  · rw [uIcc_of_le h1, uIcc_of_le (P.mono m1 m2 h1)]; exact key _ m1 _ m2 h1
  · rw [uIcc_of_ge h1, uIcc_of_ge (P.mono m2 m1 h1)]; exact key _ m2 _ m1 h1

/-- **The images of two samples.** -/
theorem image_same (hv : Vw Φ Ψ β k) (hv' : Vw Φ' Ψ' β' k) (hV : RoundCap V) (hp : Φ pole ∉ pt '' V) (hp' : Φ' pole ∉ pt '' V)
    (W : Whole C K u g) (W' : Whole C K u' g') (hk : flowing (dual K)) (hL : Loaded (dual K) C G Q R) (hζ : ∀ l, Φ (pt (u l)) = Φ' (pt (u' l))) (hij : i ≠ j)
    (hJ : Φ '' ((plainFill K g).run '' uIcc (tm K (u i) g) (tm K (u j) g)) ⊆ pt '' V)
    (hi : ∀ s, ((stoppedArm K .bare (u i) g s).map Φ).through (pt '' V)ᶜ = ((stoppedArm K .bare (u' i) g' s).map Φ').through (pt '' V)ᶜ)
    (hj : ∀ s, ((stoppedArm K .bare (u j) g s).map Φ).through (pt '' V)ᶜ = ((stoppedArm K .bare (u' j) g' s).map Φ').through (pt '' V)ᶜ) :
    Φ '' ((plainFill K g).run '' uIcc (tm K (u i) g) (tm K (u j) g)) = Φ' '' ((plainFill K g').run '' uIcc (tm K (u' i) g') (tm K (u' j) g')) := by
  rw [W.smp.img_eq hv.ext.2 hij, W'.smp.img_eq hv'.ext.2 hij]
  have e : {l | Btw K u g i j l} = {l | Btw K u' g' i j l} := by
    ext l
    have no : ∀ (u : ℕ → ℂ) (g : HField), ¬ Btw K u g i j i ∧ ¬ Btw K u g i j j := fun u g =>
      ⟨fun h => by rcases min_lt_iff.1 h.1 with a | a <;> rcases lt_max_iff.1 h.2 with b | b <;> linarith,
        fun h => by rcases min_lt_iff.1 h.1 with a | a <;> rcases lt_max_iff.1 h.2 with b | b <;> linarith⟩
    by_cases li : l = i
    · subst li; exact iff_of_false (no u g).1 (no u' g').1
    by_cases lj : l = j
    · subst lj; exact iff_of_false (no u g).2 (no u' g').2
    exact between_iff hv hv' hV hp hp' W W' hk hL hζ hJ hi hj li lj
  rw [e]
  congr 1
  exact image_congr fun l _ => hζ l

end MoT.Num.N24_9
