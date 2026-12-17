/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Basic.Scaling
import D4Packing.Capture.Near24Rotation
import D4Packing.Cases.Pairs.OnePoleLoss
import D4Packing.ContactFrames.CapHalf
import D4Packing.ContactPropagation.Corollary
import D4Packing.Counts.ContactCriterion
import D4Packing.Flags.Scalar.AffinePowerIntegral
import D4Packing.StatementDefs
import D4Packing.Flags.Scalar.IntegralTest
import D4Packing.Flags.Scalar.Coeffs24G2
import D4Packing.Flags.Scalar.Data26
import D4Packing.Flags.Scalar.Ineq26FromSignTest
import D4Packing.Flags.Scalar.Ineq27
import D4Packing.Flags.Scalar.IntegralTestSound
import D4Packing.Flags.Scalar.LemmaA1Bounds
import D4Packing.Flags.Scalar.LemmaA2
import D4Packing.Flags.Scalar.PiBounds
import D4Packing.Flags.Scalar.SignTest24
import D4Packing.Flags.Volume.Main
import D4Packing.Hypotheses.Counts
import D4Packing.Lattice.Shell.Orthogonal
import D4Packing.PeriodicEquality.Unique
import D4Packing.Rigidity.Rotation
import D4Packing.Statements
import D4Packing.Zonal.Identity

/-!
# The whole package

The default target of `lake build`. It imports every module of `D4Packing/`, among them the main
theorems (`D4Packing.Main`), printed with their axioms by `D4Packing.Statements`.
-/
