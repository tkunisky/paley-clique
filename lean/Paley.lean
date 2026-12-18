/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

-- Public definitions
public import Paley.Frozen.Defs.IndepLocalization
public import Paley.Frozen.Defs.JacobiPhase
public import Paley.Frozen.Defs.KestenMcKayDensity
public import Paley.Frozen.Defs.MellinAdjEig
public import Paley.Frozen.Defs.MellinSignedSum
public import Paley.Frozen.Defs.PaleyCliqueConst
public import Paley.Frozen.Defs.PaleyGraph
public import Paley.Frozen.Defs.ProjConferenceMatrix

-- Main theorem (0.58300) and four-axis product improvement (0.58485)
public import Paley.Higher.BlendCliqueBound
public import Paley.Higher.ProductCliqueBound

-- Headline arithmetic cancellation theorems (thm:open, thm:fouraxis, thm:sixaxis)
public import Paley.Frozen.Theorems.ArithmeticCancellation

-- Table 1 milestone bounds (Rows 1-23), structural theorems, and Mellin marginal
public import Paley.Frozen.Theorems.Bound_c1_Trivial
public import Paley.Frozen.Theorems.Bound_c59395_CubicKernel
public import Paley.Frozen.Theorems.Bound_c59455_FourthMomentSplit
public import Paley.Frozen.Theorems.Bound_c59525_SquareColumns
public import Paley.Frozen.Theorems.Bound_c59650_SquareKernel
public import Paley.Frozen.Theorems.Bound_c59760_FourSignClasses
public import Paley.Frozen.Theorems.Bound_c59795_VertexCross
public import Paley.Frozen.Theorems.Bound_c5989_RefinedAnchorExchange
public import Paley.Frozen.Theorems.Bound_c5996_AnchorExchange
public import Paley.Frozen.Theorems.Bound_c6055_SignedResidual
public import Paley.Frozen.Theorems.Bound_c6100_AnchorAverage
public import Paley.Frozen.Theorems.Bound_c6148_LengthThreePath
public import Paley.Frozen.Theorems.Bound_c625_TwoWeight
public import Paley.Frozen.Theorems.Bound_c63299_WeightedSemicircle
public import Paley.Frozen.Theorems.Bound_c64180_Semicircle
public import Paley.Frozen.Theorems.Bound_c65785_Weighted
public import Paley.Frozen.Theorems.Bound_c66195_RefinedDilation
public import Paley.Frozen.Theorems.Bound_c66605_Dilation
public import Paley.Frozen.Theorems.Bound_c68030_Linear
public import Paley.Frozen.Theorems.Bound_c68634297_Quartet
public import Paley.Frozen.Theorems.Bound_c70711_HansonPetridis
public import Paley.Frozen.Theorems.Bound_c81650_SecondMoment
public import Paley.Frozen.Theorems.Bound_c86603_FirstMoment
public import Paley.Frozen.Theorems.Main
public import Paley.Frozen.Theorems.MellinMarginal
public import Paley.Frozen.Theorems.NecklaceEstimate
public import Paley.Frozen.Theorems.PureMellinLaw
public import Paley.Frozen.Theorems.RichProjectivities
public import Paley.Frozen.Theorems.WeakSpectralPseudorandomness

-- Appendix C arithmetic monodromy toolkit
public import Paley.Arithmetic.Toolkit.AdmissiblePaths
public import Paley.Arithmetic.Toolkit.CofactorTransport
public import Paley.Arithmetic.Toolkit.ColumnL2MellinBridge
public import Paley.Arithmetic.Toolkit.ColumnObstructionAndTranslatedKernels
public import Paley.Arithmetic.Toolkit.DilatedLegendreChains
public import Paley.Arithmetic.Toolkit.ExceptionalKummerInvariant
public import Paley.Arithmetic.Toolkit.GeneralRestartClosure
public import Paley.Arithmetic.Toolkit.GeometricChain
public import Paley.Arithmetic.Toolkit.GeometricRealization
public import Paley.Arithmetic.Toolkit.GoursatAndSL2Factors
public import Paley.Arithmetic.Toolkit.GoursatKolchinRibet
public import Paley.Arithmetic.Toolkit.L2ErrorAndLisseness
public import Paley.Arithmetic.Toolkit.MellinConvolutionAlgebra
public import Paley.Arithmetic.Toolkit.MellinMultiStep
public import Paley.Arithmetic.Toolkit.MellinSheafStep
public import Paley.Arithmetic.Toolkit.MiddleConvInvolution
public import Paley.Arithmetic.Toolkit.MiddleConvolutionAlgebra
public import Paley.Arithmetic.Toolkit.MixedMellinRestart
public import Paley.Arithmetic.Toolkit.MixedOneUMellinOrdinary
public import Paley.Arithmetic.Toolkit.MovingAutomatonClosure
public import Paley.Arithmetic.Toolkit.MovingBettiControl
public import Paley.Arithmetic.Toolkit.MultiStepDilatedChains
public import Paley.Arithmetic.Toolkit.OrdinaryChains
public import Paley.Arithmetic.Toolkit.PermTransport
public import Paley.Arithmetic.Toolkit.Preparation
public import Paley.Arithmetic.Toolkit.ProductCriterionAlgebra
public import Paley.Arithmetic.Toolkit.RankOneClassification
public import Paley.Arithmetic.Toolkit.RankOneTransitions
public import Paley.Arithmetic.Toolkit.RestartExceptionClosure
public import Paley.Arithmetic.Toolkit.S3AndMCChiStep
public import Paley.Arithmetic.Toolkit.SL2IrredUniqueness
public import Paley.Arithmetic.Toolkit.SeedBoundary
public import Paley.Arithmetic.Toolkit.SheafOperators
public import Paley.Arithmetic.Toolkit.SheafPairingAndChains
public import Paley.Arithmetic.Toolkit.SymOnePresentedPartner
public import Paley.Arithmetic.Toolkit.TameEulerCurve
public import Paley.Arithmetic.Toolkit.TameFourierLisseness
public import Paley.Arithmetic.Toolkit.TameFourierSymPower
public import Paley.Arithmetic.Toolkit.TannakianAndVariation
public import Paley.Arithmetic.Toolkit.TwoUOrdinaryAndMixed
public import Paley.Arithmetic.Toolkit.UnifiedCombinatorics
public import Paley.Arithmetic.Toolkit.UnipotentClebschGordan
public import Paley.Arithmetic.Toolkit.WeilSheafMonodromyRecord
