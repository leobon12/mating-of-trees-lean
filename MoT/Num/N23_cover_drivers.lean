import MoT.Num.N23_cover_glue
import IGBlueprint.Lib.N38_3FinDefs

/-! # 23.6 (the rays), the covering: what passes between the steps of its core

The core of the covering says that near a fresh time a flow line is a conformal image of a piece of a chord. It goes through a
radial path restarted shortly before that time, then through a chart in which the radial path is a chordal one, then through
the chord itself. The notions below are the ones which these steps hand to each other. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Cover

/-- The curve `C` runs through the points of `η` up to the time `v`, in order, and is simple while it does so. -/
def ChordStart (C : Curve) (η : ℝ≥0 → ℂ) (v : ℝ≥0) : Prop :=
  ∃ τ : ℝ≥0 → ℝ, StrictMonoOn τ (Icc 0 v) ∧ ContinuousOn τ (Icc 0 v) ∧ 0 ≤ τ 0 ∧ τ v < 1 ∧
    InjOn (point C) (Icc (τ 0) (τ v)) ∧ ∀ t ∈ Icc 0 v, C.run (τ t) = pt (η t)

/-- Sets of drivers which are read up to the time `v`, and which a Brownian driver of speed `k` belongs to. -/
structure DriverSets (k : ℝ) (B : ℝ≥0 → Set (ℝ≥0 → ℝ)) : Prop where
  meas : ∀ v, MeasurableSet (B v)
  causal : ∀ v w w', EqOn w w' (Iic v) → w ∈ B v → w' ∈ B v
  full : ∀ ν : Measure CPath, IsBrownianReal canonBM ν → ∀ v, ∀ᵐ f ∂ν, (fun t => Real.sqrt k * f.1 t) ∈ B v

/-- Near the time `t₀` the radial path `r` is the conformal image of a chordal Loewner trace whose driver is in the sets `B`. -/
def ChartAt (B : ℝ≥0 → Set (ℝ≥0 → ℝ)) (r : Radial) (t₀ : ℝ) : Prop :=
  ∃ (δ : ℝ) (w : ℝ≥0 → ℝ) (v : ℝ≥0) (η : ℝ≥0 → ℂ) (c : ℝ → ℝ≥0) (U : Set ℂ) (F : ℂ → ℂ),
    0 < δ ∧ δ < t₀ ∧ Continuous w ∧ w 0 = 0 ∧ w ∈ B v ∧ InteractingSLE.IsGeneratingTrace w v η ∧
    IsOpen U ∧ DifferentiableOn ℂ F U ∧ InjOn F U ∧ MapsTo F U (IGBlueprint.D \ {0}) ∧
    StrictMonoOn c (Icc (t₀ - δ) (t₀ + δ)) ∧ ContinuousOn c (Icc (t₀ - δ) (t₀ + δ)) ∧
    ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), 0 < c t ∧ c t < v ∧ η (c t) ∈ U ∧ r.tip t.toNNReal = F (η (c t))

end MoT.N23.Cover
