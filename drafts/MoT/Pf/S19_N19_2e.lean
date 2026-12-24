import MoT.Pf.S19_N19_2d
import MoT.Pf.S19_N19_2a
import IGBlueprint.Lib.N36_2FinLnk
import IGBlueprint.Lib.N36_2FinBlo
import IGBlueprint.Lib.N48_1FinLens
import IGBlueprint.Lib.N1_1Lift

/-!
# Node 19.N19.2, helpers: the disks of the future half and their blocks

For a typical field the disk containing a target is a component of the interior of the future, it carries one block of the curve,
its filling is the block in its chart, and the disks are listed once by the first target of the list in each.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin MoT MoT.Sfc
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin hiding off fld
open IGBlueprint.Lib.N36_2Fin (Fit)

namespace MoT.Pf.S19_N19_2

/-! ### Components under an embedding -/

theorem image_component {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f)
    {W : Set X} {x : X} (hx : x ∈ W) : connectedComponentIn (f '' W) (f x) = f '' connectedComponentIn W x := by
  have hfx : f x ∈ f '' W := mem_image_of_mem f hx
  refine Subset.antisymm ?_ ?_
  · set C := connectedComponentIn (f '' W) (f x) with hC
    have hCr : C ⊆ range f := (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
    have e : f '' (f ⁻¹' C) = C := image_preimage_eq_of_subset hCr
    have h1 : IsPreconnected (f ⁻¹' C) := by
      rw [← hf.isInducing.isPreconnected_image, e]
      exact isPreconnected_connectedComponentIn
    have h2 : f ⁻¹' C ⊆ W := fun y hy => by
      obtain ⟨w, hw, hwe⟩ := connectedComponentIn_subset _ _ hy
      rwa [← hf.injective hwe]
    have h3 : x ∈ f ⁻¹' C := mem_connectedComponentIn hfx
    rw [← e]
    exact image_mono (h1.subset_connectedComponentIn h3 h2)
  · exact (isPreconnected_connectedComponentIn.image f hf.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hx)) (image_mono (connectedComponentIn_subset _ _))

theorem pt_embedding : IsEmbedding pt := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding

/-! ### The order of the blocks of a curve -/

/-- Two disjoint disks each with one block of the curve are entered in the order of any two points of the curve in them. -/
theorem firstIn_lt {A : Curve} {V V' : Set Sph} (hV : IsOpen V) (hV' : IsOpen V') (hd : Disjoint V V')
    (hc : closure (A.inRegion V) = Icc (A.firstIn V) (A.lastIn V))
    (hc' : closure (A.inRegion V') = Icc (A.firstIn V') (A.lastIn V'))
    {s s' : ℝ} (hs : s ∈ A.inRegion V) (hs' : s' ∈ A.inRegion V') (h : s ≤ s') : A.firstIn V < A.firstIn V' := by
  have l1 := N36_2Fin.region_lt (A := A) hV ⟨s, hs⟩
  have l2 := N36_2Fin.region_lt (A := A) hV' ⟨s', hs'⟩
  have m1 : s ∈ Icc (A.firstIn V) (A.lastIn V) := hc ▸ subset_closure hs
  have m2 : s' ∈ Icc (A.firstIn V') (A.lastIn V') := hc' ▸ subset_closure hs'
  have key : ∀ {U U' : Set Sph}, IsOpen U → IsOpen U' → Disjoint U U' →
      closure (A.inRegion U) = Icc (A.firstIn U) (A.lastIn U) →
      closure (A.inRegion U') = Icc (A.firstIn U') (A.lastIn U') →
      ∀ x, x ∈ Ioo (A.firstIn U) (A.lastIn U) → x ∈ Ioo (A.firstIn U') (A.lastIn U') → False := by
    intro U U' hU hU' hUU hcU hcU' x hx hx'
    set J := Ioo (A.firstIn U) (A.lastIn U) ∩ Ioo (A.firstIn U') (A.lastIn U') with hJ
    have hJo : IsOpen J := isOpen_Ioo.inter isOpen_Ioo
    have hxU : x ∈ closure (A.inRegion U) := by rw [hcU]; exact Ioo_subset_Icc_self hx
    obtain ⟨y, hyJ, hyU⟩ := mem_closure_iff.1 hxU J hJo ⟨hx, hx'⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (N36_2Fin.region_open (A := A) hU hyU)
    have hyU' : y ∈ closure (A.inRegion U') := by rw [hcU']; exact Ioo_subset_Icc_self hyJ.2
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hyU' (Metric.ball y ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
    have hwU : w ∈ A.inRegion U := hball (Metric.mem_ball.1 hw1) hw2.1
    exact Set.disjoint_left.1 hUU hwU.2 hw2.2
  rcases lt_trichotomy (A.firstIn V) (A.firstIn V') with h1 | h1 | h1
  · exact h1
  · refine (key hV hV' hd hc hc' ((A.firstIn V + min (A.lastIn V) (A.lastIn V')) / 2) ?_ ?_).elim
    · have : A.firstIn V < min (A.lastIn V) (A.lastIn V') := lt_min l1 (h1 ▸ l2)
      exact ⟨by linarith, by linarith [min_le_left (A.lastIn V) (A.lastIn V')]⟩
    · have : A.firstIn V < min (A.lastIn V) (A.lastIn V') := lt_min l1 (h1 ▸ l2)
      exact ⟨by linarith, by linarith [min_le_right (A.lastIn V) (A.lastIn V')]⟩
  · have h2 : A.lastIn V' ≤ A.firstIn V := by
      by_contra hcon
      rw [not_le] at hcon
      refine key hV hV' hd hc hc' ((A.firstIn V + min (A.lastIn V) (A.lastIn V')) / 2) ?_ ?_
      · have : A.firstIn V < min (A.lastIn V) (A.lastIn V') := lt_min l1 hcon
        exact ⟨by linarith, by linarith [min_le_left (A.lastIn V) (A.lastIn V')]⟩
      · have : A.firstIn V < min (A.lastIn V) (A.lastIn V') := lt_min l1 hcon
        exact ⟨by linarith, by linarith [min_le_right (A.lastIn V) (A.lastIn V')]⟩
    have e : s = s' := le_antisymm h (m2.2.trans (h2.trans m1.1))
    exact (Set.disjoint_left.1 hd hs.2 (e ▸ hs'.2)).elim

namespace Setting

variable {k : ℝ} (s : Setting k)

/-- The curve of the future half. -/
def half' (g : PlaneField) : Curve := (ctr k g).side (s.q s.j0) .right

/-- The chart of the disk, a function of the walls. -/
def chart (n : ℕ) (w : Walls) : SphereMap := (s.lw n w).chartAt (s.q s.j0)

/-- The time at which the future half enters the disk. -/
def lab (n : ℕ) (g : PlaneField) : ℝ := (s.half' g).firstIn (onSphere (s.win n (s.Wa g)))

/-- The field of the disk in its chart. -/
def cf (γ : ℝ) (n : ℕ) (φ g : PlaneField) : Fld hWin := chg γ hWin (localCoord (s.chart n (s.Wa g))) φ

/-- The list of the disks of the future half, at the index of the first target in each. -/
def Rr (γ : ℝ) (φ g : PlaneField) : RawChain (Dec hWin 1) := fun n =>
  if s.occ n g then some (s.lab n g, (s.cf γ n φ g, fun _ => s.fil n g)) else none

/-- What holds for a typical field. -/
structure Typ (g : PlaneField) : Prop where
  geo : Geo k s.q (s.L · g) (s.R · g) (ctr k g)
  fine : ∀ n, ∃ e, Fine k (s.d n) s.q (s.L · g) (s.R · g) (ctr k g) e
  lens : ∀ l, Fit k (s.L s.j0 g) (s.R s.j0 g) l →
    l.traversalOf (s.q s.j0) (s.half' g) = plainFill (dual k) (-(l.unsigned k (s.q s.j0) (s.sc g)))
  area : (ctr k g).atArea
  cent : (ctr k g).centered
  mem : ctr k g ∈ N32_3Fin.Gd

theorem lens_ae : ∀ᵐ g ∂plaw (sd k), ∀ l, Fit k (s.L s.j0 g) (s.R s.j0 g) l →
    l.traversalOf (s.q s.j0) (s.half' g) = plainFill (dual k) (-(l.unsigned k (s.q s.j0) (s.sc g))) := by
  have hk := s.flow
  have h := N48_1Fin.lensEq_of (K := dual k) (dual_wide hk) (filling hk).2.1
  unfold N36_2Fin.LensEq at h
  rw [dual_dual hk] at h
  have h1 := h (s.q s.j0) (s.L s.j0) (s.R s.j0) ⟨((s.base 0).left s.j0).2, ((s.base 0).right s.j0).2⟩
  filter_upwards [h1] with g hg l hl
  exact hg l hl

theorem typ_ae : ∀ᵐ g ∂plaw (sd k), s.Typ g := by
  have hk := s.flow
  have hfine : ∀ᵐ g ∂plaw (sd k), ∀ n, ∃ e, Fine k (s.d n) s.q (s.L · g) (s.R · g) (ctr k g) e :=
    ae_all_iff.2 fun n => (s.base n).geo.mono fun _ hg => chainStep_of_grow growStep _ _ _ _ _ _ hk (s.base n).sites hg
  filter_upwards [(s.base 0).geo, hfine, s.lens_ae, ctr_ae hk] with g h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4.1, h4.2, ⟨h4.1.1, h4.1.2.1⟩⟩

variable {s}
variable {g : PlaneField}

/-- The open future half. -/
abbrev Wg (s : Setting k) (g : PlaneField) : Set ℂ := points ((ctr k g).openSide (s.q s.j0) .right)

theorem fut_iff (T : s.Typ g) (n : ℕ) : g ∈ s.fut n ↔ s.d n ∈ s.Wg g :=
  T.geo.prj_act (s.base n).sites s.j0

/-- The disk of a target of the future half is a component of it, with one block of the curve. -/
theorem disk (T : s.Typ g) {n : ℕ} (hn : g ∈ s.fut n) :
    s.d n ∈ points (s.win n (s.Wa g)) ∧ points (s.win n (s.Wa g)) = connectedComponentIn (s.Wg g) (s.d n) ∧
    Extended (s.chart n (s.Wa g)) half (onSphere (s.win n (s.Wa g))) ∧
    (s.lw n (s.Wa g)).orderedBlock (s.q s.j0) (s.half' g) ∧
    Fit k (s.L s.j0 g) (s.R s.j0 g) (s.lw n (s.Wa g)) := by
  obtain ⟨e, he⟩ := T.fine n
  obtain ⟨hw, hmem, -⟩ := he.ident s.j0 hn
  have hfit : Fit k (s.L s.j0 g) (s.R s.j0 g) (s.lw n (s.Wa g)) :=
    N36_2Fin.Fie.fit_len (s.base n).sites T.geo hn
  have hw' : (s.lw n (s.Wa g)).atWalls k (wls (s.L s.j0 g) (s.R s.j0 g)) .right := hfit.1
  have hm' : s.d n ∈ points (s.win n (s.Wa g)) := hmem
  have dd := N36_2Fin.disk_data (L := fun i => s.L i g) (R := fun i => s.R i g) T.geo (i := s.j0) hw'
  have hext : Extended (s.chart n (s.Wa g)) half (onSphere (s.win n (s.Wa g))) := dd.1
  refine ⟨hm', ?_, hext, dd.2.1, hfit⟩
  have hV : IsPreconnected (points (s.win n (s.Wa g))) := by
    rw [← pt_embedding.isInducing.isPreconnected_image]
    have h1 : IsPreconnected (s.chart n (s.Wa g) '' half) := by
      refine IsPreconnected.image ?_ _ hext.1.2.2.2.1
      exact (convex_halfSpace_im_gt 0).isPreconnected.image _ pt_embedding.continuous.continuousOn
    rw [hext.1.2.2.1.image_eq] at h1
    exact h1
  rcases le_or_gt k 2 with hk | hk
  · have e1 : points (s.win n (s.Wa g)) = s.Wg g := congrArg points ((T.geo.one hk s.j0).2 _ hw').1
    refine Subset.antisymm (hV.subset_connectedComponentIn hm' (le_of_eq e1)) ?_
    rw [e1]; exact connectedComponentIn_subset _ _
  · obtain ⟨x, -, hx⟩ := ((T.geo.many hk s.j0 .right).2.2 _ hw').2.2.1
    have hm2 : s.d n ∈ connectedComponentIn (s.Wg g) x := hx ▸ hm'
    exact hx.trans (connectedComponentIn_eq hm2)

/-- Every component of the future half is the disk of exactly one occupied index. -/
theorem exists_unique_disk (T : s.Typ g) {U : Set Sph} (hU : IsComp (onSphere ((ctr k g).openSide (s.q s.j0) .right)) U) :
    ∃! n, s.occ n g ∧ onSphere (s.win n (s.Wa g)) = U := by
  obtain ⟨z, ⟨x, hx, rfl⟩, rfl⟩ := hU
  have e := image_component pt_embedding (W := s.Wg g) hx
  set C := connectedComponentIn (s.Wg g) x with hC
  have hCo : IsOpen C := ((ctr k g).openSide (s.q s.j0) .right).isOpen.connectedComponentIn
  obtain ⟨y, hyC, hyd⟩ := N32_1Fin.dense_dy.inter_open_nonempty C hCo ⟨x, mem_connectedComponentIn hx⟩
  have hex : ∃ n, s.d n ∈ C := by
    obtain ⟨n, hn⟩ : y ∈ range s.d := s.d_range ▸ hyd
    exact ⟨n, hn ▸ hyC⟩
  have hwin : ∀ m, s.d m ∈ C → g ∈ s.fut m ∧ points (s.win m (s.Wa g)) = C := fun m hm => by
    have hf : g ∈ s.fut m := (fut_iff T m).2 (connectedComponentIn_subset _ _ hm)
    exact ⟨hf, (disk T hf).2.1.trans (connectedComponentIn_eq hm).symm⟩
  set n := Nat.find hex with hn
  have hnC : s.d n ∈ C := Nat.find_spec hex
  obtain ⟨hf, hw⟩ := hwin n hnC
  have hocc : s.occ n g := ⟨hf, fun i hi hm => Nat.find_min hex hi (hw ▸ hm)⟩
  have hsph : onSphere (s.win n (s.Wa g)) = connectedComponentIn (onSphere ((ctr k g).openSide (s.q s.j0) .right)) (pt x) := by
    show pt '' points (s.win n (s.Wa g)) = connectedComponentIn (pt '' s.Wg g) (pt x)
    rw [e, hw]
  refine ⟨n, ⟨hocc, hsph⟩, fun m ⟨hm, hme⟩ => ?_⟩
  have hme' : points (s.win m (s.Wa g)) = C := by
    have h1 : pt '' points (s.win m (s.Wa g)) = pt '' C := hme.trans e
    exact pt_embedding.injective.image_injective h1
  have hdm : s.d m ∈ C := hme' ▸ (disk T hm.1).1
  have h1 : n ≤ m := Nat.find_min' hex hdm
  rcases h1.lt_or_eq with h | h
  · exact absurd (hme'.symm ▸ hnC) (hm.2 n h)
  · exact h.symm

/-- **The list of the disks is a list of the future half.** -/
theorem isHalf_right (γ : ℝ) (φ : PlaneField) (T : s.Typ g) : IsHalf γ φ (ctr k g) 0 .right (s.Rr γ φ g) := by
  have hA : outward (ctr k g) 0 .right = s.half' g := by
    rw [outward_right T.cent]
    unfold half'
    rw [s.q0]
  have hW : IGBlueprint.win (halfImage (ctr k g) 0 .right) = (ctr k g).openSide (s.q s.j0) .right := by
    rw [halfImage_zero T.area T.cent, s.q0]
    rfl
  unfold IsHalf
  simp only [hA, hW]
  refine ⟨fun n => onSphere (s.win n (s.Wa g)), ?_, ?_⟩
  · intro n l p hr
    unfold Rr at hr
    split_ifs at hr with hocc
    have h1 := Option.some.inj hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    obtain ⟨hm, hcomp, hext, hob, hfit⟩ := disk T hocc.1
    refine ⟨⟨pt (s.d n), ⟨s.d n, (fut_iff T n).1 hocc.1, rfl⟩, ?_⟩, rfl, ?_⟩
    · show pt '' points (s.win n (s.Wa g)) = _
      rw [hcomp]
      exact (image_component pt_embedding ((fut_iff T n).1 hocc.1)).symm
    · have htr := T.lens _ hfit
      have hsp := Classical.epsilon_spec (p := (s.lw n (s.Wa g)).inCoordinates (s.q s.j0) (s.half' g)) hob.2.2.2.exists
      change (s.lw n (s.Wa g)).inCoordinates (s.q s.j0) (s.half' g)
        ((s.lw n (s.Wa g)).traversalOf (s.q s.j0) (s.half' g)) at hsp
      rw [htr] at hsp
      refine ⟨s.chart n (s.Wa g), _, _, ⟨hext, rfl, rfl⟩, rfl, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
  · intro U hU
    obtain ⟨n, ⟨h1, h2⟩, h3⟩ := exists_unique_disk T hU
    refine ⟨n, ⟨?_, h2⟩, fun m ⟨hm, hme⟩ => h3 m ⟨?_, hme⟩⟩
    · unfold Rr; rw [ite_eq_left h1]; rfl
    · by_contra hcon
      unfold Rr at hm
      rw [ite_eq_right hcon] at hm
      exact Bool.false_ne_true hm

end Setting

end MoT.Pf.S19_N19_2
