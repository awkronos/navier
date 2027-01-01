import Navier.Hopf.SignedReconnectionCompass
import Navier.APIPin
import Navier.Analysis.AprioriCriticalControlQuantifiers
import Navier.Analysis.BKMEnvAxis
import Navier.Analysis.BKMEnvCut
import Navier.Analysis.BKMForcedBreakdownNecessity
import Navier.Analysis.BKMLogBootstrap
import Navier.Analysis.BKMProfileEnvelope
import Navier.Analysis.BKMProfileGronwallPair
import Navier.Analysis.BKMProfileRateBound
import Navier.Analysis.BKMProfileSelectedEnvelope
import Navier.Analysis.BKMVorticityIntegralDivergence
import Navier.Analysis.BealeKatoMajda
import Navier.Analysis.BiotSavartKernel
import Navier.Analysis.CKNCylinderGeometry
import Navier.Analysis.CKNDensity
import Navier.Analysis.CKNIntegralScaling
import Navier.Analysis.CKNMeasureTransport
import Navier.Analysis.CZNearField
import Navier.Analysis.ComplexFrequencyHeatLeray
import Navier.Analysis.MarkedFrequencyReflection
import Navier.Analysis.MarkedTransportObstructions

import Navier.Analysis.ComplexLerayNorm
import Navier.Analysis.ComplexLerayProjection
import Navier.Analysis.ConditionalRegularity
import Navier.Analysis.ContinuationScaleSelfImprovement
import Navier.Analysis.ClassRestartDecomposition
import Navier.Analysis.ClassRestartLocallyUniform
import Navier.Analysis.ContinuousLeiLinSpace
import Navier.Analysis.ContinuousLeiLinTimeDuhamel
import Navier.Analysis.ContinuousLeiLinDissipation
import Navier.Analysis.ContinuousLeiLinSelfMap
import Navier.Analysis.ContinuousLeiLinSelfMapAudit
import Navier.Analysis.ContinuousLeiLinContraction
import Navier.Analysis.ContinuousLeiLinAdmissibleContraction
import Navier.Analysis.ContinuousLeiLinMixedX1
import Navier.Analysis.ContinuousLeiLinBanachContraction
import Navier.Analysis.ContinuousLeiLinPhysicalCarrier
import Navier.Analysis.ContinuousLeiLinReality
import Navier.Analysis.ContinuousLeiLinPhysicalReality
import Navier.Analysis.ContinuousLeiLinPhysicalVelocity
import Navier.Analysis.ContinuousLeiLinPhysicalIntegrability
import Navier.Analysis.ContinuousLeiLinPhysicalRegularity
import Navier.Analysis.ContinuousLeiLinPhysicalSmoothing
import Navier.Analysis.ContinuousLeiLinDuhamelPhysicalSmoothing
import Navier.Analysis.ContinuousLeiLinFrequencyODE
import Navier.Analysis.ContinuousLeiLinODEDominationSupply
import Navier.Analysis.ContinuousLeiLinOb4FrequencyODESupply
import Navier.Analysis.ContinuousLeiLinMildFixedPointPointwise
import Navier.Analysis.ContinuousLeiLinPhysicalODEDomination
import Navier.Analysis.ContinuousLeiLinRecentTailInputs
import Navier.Analysis.ContinuousLeiLinLinkedComplete
import Navier.Analysis.ContinuousLeiLinActualSlots
import Navier.Analysis.ContinuousLeiLinTrajectoryLift
import Navier.Analysis.ContinuousLeiLinTrajectoryMeasurability
import Navier.Analysis.ContinuousLeiLinRepresentativeInvariant
import Navier.Analysis.ContinuousLeiLinCommonRepresentative
import Navier.Analysis.ContinuousLeiLinRepresentativeIntegrability
import Navier.Analysis.ContinuousLeiLinEverywhereRepresentative
import Navier.Analysis.ContinuousLeiLinBoxRepresentative
import Navier.Analysis.ContinuousLeiLinBoxProduct
import Navier.Analysis.ContinuousLeiLinBoxInterpolation
import Navier.Analysis.ContinuousLeiLinBoxB1Joint
import Navier.Analysis.ContinuousLeiLinBoxD3Joint
import Navier.Analysis.ContinuousLeiLinBoxD3Output
import Navier.Analysis.ContinuousLeiLinBoxD3Measurability
import Navier.Analysis.ContinuousLeiLinBoxD3Maximal
import Navier.Analysis.ContinuousLeiLinBoxD3AE
import Navier.Analysis.ContinuousLeiLinBoxSelfMap
import Navier.Analysis.ContinuousLeiLinRepresentativeDistance
import Navier.Analysis.ContinuousLeiLinCommonContraction
import Navier.Analysis.ContinuousLeiLinActualPolarization
import Navier.Analysis.ContinuousLeiLinLiftDistance
import Navier.Analysis.ContinuousLeiLinActualContraction
import Navier.Analysis.ContinuousLeiLinActualMixedSource
import Navier.Analysis.ContinuousLeiLinActualMixedJoint
import Navier.Analysis.ContinuousLeiLinActualMixedB1
import Navier.Analysis.ContinuousLeiLinActualMixedD3
import Navier.Analysis.ContinuousLeiLinActualMixedRightJoint
import Navier.Analysis.ContinuousLeiLinActualMixedRightB1
import Navier.Analysis.ControlNRecord31
import Navier.Analysis.ConvectionCurl
import Navier.Analysis.ConvectionLadyzhenskaya
import Navier.Analysis.ConvectionTrilinear
import Navier.Analysis.CoordinatePDEBridge
import Navier.Analysis.Covariance
import Navier.Analysis.CriticalControlDecomposition
import Navier.Analysis.CriticalL3
import Navier.Analysis.CriticalL3Integrable
import Navier.Analysis.CriticalLp
import Navier.Analysis.CriticalMildDuhamelBochner
import Navier.Analysis.CriticalMildGalileanVolterra
import Navier.Analysis.CriticalMildGlobalTrajectoryReality
import Navier.Analysis.CriticalMildHeatCarrierAlgebra
import Navier.Analysis.CriticalMildHeatFlowLinear
import Navier.Analysis.CriticalMildLocalSelection
import Navier.Analysis.CriticalMildPathFixedPoint
import Navier.Analysis.CriticalMildReachableTimes
import Navier.Analysis.CriticalMildRealityPreservation
import Navier.Analysis.CriticalMildRestart
import Navier.Analysis.CriticalMildRestartFixedPoint
import Navier.Analysis.CriticalMildSecondStrongDerivative
import Navier.Analysis.CriticalMildSelfMap
import Navier.Analysis.CriticalMildSmallDataGlobal
import Navier.Analysis.CriticalMildTrajectoryReality
import Navier.Analysis.CriticalProfileAction
import Navier.Analysis.CompactSupportHelicity
import Navier.Analysis.CompactSupportSteadyObstruction
import Navier.Analysis.CompactSupportTimeDependentObstruction
import Navier.Analysis.CurlDerivativeBridge
import Navier.Analysis.CurlIdentities
import Navier.Analysis.CutoffEnstrophy
import Navier.Analysis.CutoffIntegrationByParts
import Navier.Analysis.DissipativeODEGlobal
import Navier.Analysis.DivFreeGradientEnstrophy
import Navier.Analysis.ESSInputs
import Navier.Analysis.EnergyConvectionCancellation
import Navier.Analysis.EnergyConvectionIntegral
import Navier.Analysis.CarnotEnergyBridge
import Navier.Analysis.RadialWorkDebitBridge
import Navier.Analysis.RegularityConductor
import Navier.Analysis.EnergyDerivativeUnderIntegral
import Navier.Analysis.EnergyDissipation
import Navier.Analysis.EnergyInstantaneousIntegralBalance
import Navier.Analysis.EnergyNormBridge
import Navier.Analysis.EnergyOfficialClause
import Navier.Analysis.EnergyPointwiseBalance
import Navier.Analysis.EnergyPressureCancellation
import Navier.Analysis.EnergyPressureIntegral
import Navier.Analysis.EnergyTimeDerivative
import Navier.Analysis.EnergyViscousDissipation
import Navier.Analysis.EnergyViscousIntegral
import Navier.Analysis.Enstrophy
import Navier.Analysis.EnstrophyLimit
import Navier.Analysis.EnstrophyPointwise
import Navier.Analysis.EnvelopeDatumSeed
import Navier.Analysis.EnvelopeFourierUniqueness
import Navier.Analysis.EnvelopePropagation
import Navier.Analysis.EnvelopeRepFamily
import Navier.Analysis.FloatExpCrossover
import Navier.Analysis.ForceCoordinateBridge
import Navier.Analysis.ForceCoordinateDecayBridge
import Navier.Analysis.ForceMultiIndexConvention
import Navier.Analysis.ForceMultiIndexObstruction
import Navier.Analysis.ForceNormBridge
import Navier.Analysis.ForcedEnergyBalance
import Navier.Analysis.FourierBridge
import Navier.Analysis.FourierMajorant
import Navier.Analysis.FourierWeightedPlancherel
import Navier.Analysis.FrequencyCascadeObstruction
import Navier.Analysis.FrequencyDuhamel
import Navier.Analysis.FrequencyHeatLeray
import Navier.Analysis.FrequencyMildGlobal
import Navier.Analysis.GagliardoNirenberg
import Navier.Analysis.GalerkinBasis
import Navier.Analysis.GB_CurlEigenfieldObstruction
import Navier.Analysis.GB_CurlNoncommuteFirstMode
import Navier.Analysis.GalerkinCurlGraphDensity
import Navier.Analysis.GalerkinEnergyBudget
import Navier.Analysis.GalerkinHMinusOne
import Navier.Analysis.GalerkinModeData
import Navier.Analysis.GlobalRegularityCrownCore
import Navier.Analysis.GlobalRegularityEndpoint
import Navier.Analysis.GramSchmidt
import Navier.Analysis.GronwallAffine
import Navier.Analysis.MarkedEvolutionTransport
import Navier.Analysis.HalfSpaceConsumerBridge
import Navier.Analysis.HalfSpaceSmoothnessBridge
import Navier.Analysis.HeatSemigroupSmoothing
import Navier.Analysis.PeriodicHeatKernelPoissonDuality
import Navier.Analysis.PeriodicHeatKernelDecayBounds
import Navier.Analysis.MoonshineHeatModularPin
import Navier.Analysis.KatoPonceLeibniz
import Navier.Analysis.Ladyzhenskaya
import Navier.Analysis.LatticeCriticalDissipationKernel
import Navier.Analysis.LeiLinBilinear
import Navier.Analysis.LeiLinCoerciveTerminal
import Navier.Analysis.LeiLinCriticalMechanism
import Navier.Analysis.LeiLinFixedPoint
import Navier.Analysis.LeiLinLinearEstimate
import Navier.Analysis.LeiLinPositiveRestart
import Navier.Analysis.LeiLinPositiveRestartBootstrap
import Navier.Analysis.LeiLinPositiveRestartCancellation
import Navier.Analysis.LeiLinPositiveRestartEnergy
import Navier.Analysis.LeiLinPositiveRestartFourier
import Navier.Analysis.LeiLinPositiveRestartFractional
import Navier.Analysis.LeiLinPositiveRestartGalerkin
import Navier.Analysis.LeiLinPositiveRestartMild
import Navier.Analysis.LeiLinSmallDataObstruction
import Navier.Analysis.LeiLinSpace
import Navier.Analysis.LeiLinTimeMixed
import Navier.Analysis.LerayProjection
import Navier.Analysis.LerayWeak
import Navier.Analysis.LittlewoodPaleyBlock
import Navier.Analysis.LittlewoodPaleyPartition
import Navier.Analysis.LittlewoodPaleyPhysical
import Navier.Analysis.LocalEnstrophyBalance
import Navier.Analysis.LocalExistenceViscosityReduction
import Navier.Analysis.MadelungDegeneracySharpness
import Navier.Analysis.MultiFrequencyMild
import Navier.Analysis.OfficialABEncoding
import Navier.Analysis.ParabolicCaccioppoli
import Navier.Analysis.PeriodicClassicalUniqueness
import Navier.Analysis.PeriodicConstructedBreakdown
import Navier.Analysis.PeriodicEnstrophyControl
import Navier.Analysis.PeriodicGalileanReduction
import Navier.Analysis.PeriodicInitialPhysicalEvolution
import Navier.Analysis.PeriodicMildOfficialEquation
import Navier.Analysis.PeriodicMildTimeDerivativeReconstruction
import Navier.Analysis.PeriodicNativeEnergyBalance
import Navier.Analysis.ChartEnergyPullback
import Navier.Analysis.PeriodicNonlinearFourierReconstruction
import Navier.Analysis.PeriodicPressureEllipticGain
import Navier.Analysis.PeriodicChartContinuity
import Navier.Analysis.PeriodicQuotientBridge
import Navier.Analysis.PeriodicRealizationSchwartzObstruction
import Navier.Analysis.PeriodicSurfaceGuards
import Navier.Analysis.PhysicalLocalEvolution
import Navier.Analysis.PhysicalPeriodicCoerciveShellControl
import Navier.Analysis.ModalForcingCertificate
import Navier.Analysis.PhysicalPeriodicCriticalGoodTime
import Navier.Analysis.PhysicalPeriodicDissipationBudget
import Navier.Analysis.PhysicalPeriodicDissipationHeatRestart
import Navier.Analysis.PhysicalPeriodicEnergyDuhamelSmoothing
import Navier.Analysis.PhysicalPeriodicGoodTimeSelection
import Navier.Analysis.PhysicalPeriodicHighEnergyBootstrap
import Navier.Analysis.PhysicalPeriodicWeightedFluxCommutator
import Navier.Analysis.PressureGaugeObstruction
import Navier.Analysis.PressureL2Riesz
import Navier.Analysis.PressureNormalization
import Navier.Analysis.PressurePoisson
import Navier.Analysis.MadelungTransportIdentity
import Navier.Analysis.TransportObservation
import Navier.Analysis.ActiveTransportObservation
import Navier.Analysis.MadelungDecoderCurlObstruction
import Navier.Analysis.PressureStressTensor
import Navier.Analysis.QuantumVortexRegularity
import Navier.Analysis.QuantumVortexWinding
import Navier.Analysis.VortexSeamFlux
import Navier.Analysis.VorticityClosedChain
import Navier.Analysis.RieszKolmogorov
import Navier.Analysis.RegularityConductor
import Navier.Analysis.RestartBKMConsumer
import Navier.Analysis.RestartEnergyControl
import Navier.Analysis.RestartPerturbationBudget
import Navier.Analysis.TemporalSeamImpulse
import Navier.Analysis.RestartPaste
import Navier.Analysis.RestartChartAdmissibility
import Navier.Analysis.PeriodicForcedAlternatives
import Navier.Analysis.ScaledConstructedBreakdown
import Navier.Analysis.ScaledCutoff
import Navier.Analysis.SchwartzComponentBound
import Navier.Analysis.SchwartzConventionEquivalence
import Navier.Analysis.SeeleyExtension
import Navier.Analysis.SeeleyGlue
import Navier.Analysis.SeeleyMoments
import Navier.Analysis.SeeleyReflection
import Navier.Analysis.SeeleySynthesis
import Navier.Analysis.SingularIntegralPrelims
import Navier.Analysis.SobolevEmbedding
import Navier.Analysis.SobolevGNS
import Navier.Analysis.SourceL1X1BoxFalsification
import Navier.Analysis.SpinorMadelungYangMillsBridge
import Navier.Analysis.TriadUnitarySymmetry
import Navier.Analysis.TypedCoordinateEndpoints
import Navier.Analysis.UnifiedDimCriticalityBridge
import Navier.Analysis.UniformDecayDominated
import Navier.Analysis.VacuityAudit
import Navier.Analysis.VectorCalculus
import Navier.Analysis.ViscosityAdmissibility
import Navier.Analysis.ViscosityEndpoints
import Navier.Analysis.ViscosityForceDecay
import Navier.Analysis.ViscosityTransport
import Navier.Analysis.Vorticity
import Navier.Analysis.AffineMaterialVortexFlux
import Navier.Analysis.VorticityStretchingDeWitt
import Navier.Analysis.AxialVortexMaterialFlux
import Navier.Analysis.VorticityTransport
import Navier.Analysis.TwistedStarStrain
import Navier.Analysis.SixRayShear
import Navier.Analysis.WeightIntegrability
import Navier.Analysis.WeightedCommutator
import Navier.Analysis.WholeSpaceCarrierReconstruction
import Navier.Analysis.WholeSpaceHeatCurlClosedEvolution
import Navier.Analysis.WholeSpaceHeatCurlTerminalTrace
import Navier.Analysis.WholeSpaceHeatThirdDerivative
import Navier.Analysis.WholeSpaceSolenoidalHeatConvectionIntegrability
import Navier.Analysis.WholeSpaceSolenoidalHeatConvectionLimit
import Navier.Analysis.WholeSpaceSolenoidalHeatFullViscousLimit
import Navier.Analysis.WholeSpaceSolenoidalHeatIntegratedRhsLimit
import Navier.Analysis.WholeSpaceSolenoidalHeatRhsIntervalIdentification
import Navier.Analysis.WholeSpaceSolenoidalHeatViscousCorrectionLimit
import Navier.Analysis.WholeSpaceSolenoidalHeatViscousCutoffLimit
import Navier.Analysis.WholeSpaceSolenoidalHeatViscousDomination
import Navier.Analysis.WholeSpaceSolenoidalHeatViscousIntegrability
import Navier.Analysis.WholeSpaceRestartMildInterface
import Navier.Analysis.WholeSpaceRestartX2BudgetWiring
import Navier.Analysis.WickRotationModes
import Navier.Analysis.WienerAlgebraConvolution
import Navier.Analysis.WienerConvention
import Navier.Analysis.WienerL1Carrier
import Navier.Analysis.WienerLocalMild
import Navier.Analysis.WienerMildGood
import Navier.Analysis.WienerMoments
import Navier.Analysis.WienerPhysicalPDE
import Navier.Analysis.WienerPlancherel
import Navier.Analysis.WienerPhysicalAssembly
import Navier.Analysis.WienerPressureSmooth
import Navier.Analysis.WienerLocalExistence
import Navier.Analysis.WienerLinfBound
import Navier.Analysis.WienerEnergyCancel
import Navier.Analysis.WienerEnergy
import Navier.Analysis.WienerLocalClassical
import Navier.Analysis.ClassDecomposition
import Navier.Analysis.WienerRegularity
import Navier.Analysis.WienerRegularityFull
import Navier.Analysis.DampedThresholdGronwall
import Navier.Analysis.SobolevInterpolation
import Navier.Analysis.RegularRestart
import Navier.Analysis.RegularUniqueness
import Navier.Analysis.ExternalNonuniquenessBoundary
import Navier.Analysis.RestartUniqueness
import Navier.Analysis.CompositionBudget
import Navier.Analysis.RestartDepthCalculus
import Navier.Analysis.PairBudgetUniqueness
import Navier.Analysis.WienerGevrey
import Navier.Analysis.WienerRestartShift
import Navier.Analysis.FourierL2Agree
import Navier.Analysis.WienerDatumSmooth
import Navier.Analysis.WienerPiece
import Navier.Analysis.WienerSobolevL1
import Navier.Analysis.PressureAgree
import Navier.Analysis.StripOfPiece
import Navier.Analysis.WienerRestartLeaf
import Navier.Analysis.HorizonFreeBudgetRestart
import Navier.Analysis.WienerHigherEnergy
import Navier.Analysis.L4Interpolation
import Navier.Analysis.WienerGradLog
import Navier.Analysis.WienerPointwiseBridge
import Navier.Analysis.WienerPointwiseODE
import Navier.Analysis.WienerReality
import Navier.Analysis.WienerSchwartzLocal
import Navier.Analysis.WienerSchwartzSmooth
import Navier.Analysis.WienerSmoothPath
import Navier.Analysis.ZeroDataGlobal
import Navier.AxiomAudit
import Navier.Breakdown.CompactPathBreakdown
import Navier.Breakdown.CompactSmoothForce
import Navier.Breakdown.ConstructedBreakdown
import Navier.Breakdown.DeadlineParameterizedWholeSpaceBreakdown
import Navier.Breakdown.ForceRecovery
import Navier.Breakdown.MaximalNonextension
import Navier.Breakdown.OfficialCDEncoding
import Navier.Breakdown.Restriction
import Navier.ConditionalAudit
import Navier.ConventionBridges
import Navier.EnergyObstruction
import Navier.MixedNormScaling
import Navier.OfficialProblem
import Navier.Analysis.ClassicalSeamTrace
import Navier.OfficialSurfaceSignatures
import Navier.Problem
import Navier.Routes.R7.ExactSymbol
import Navier.Routes.R7.FieldLeakage
import Navier.Routes.R7.FiniteAmplitudeDynamics
import Navier.Routes.R7.FiniteConvolution
import Navier.Routes.R7.FiniteReality
import Navier.Routes.R7.FiniteSupportClosureObstruction
import Navier.Routes.R7.FullFieldLeakage
import Navier.Routes.R7.FullSixModeBalance
import Navier.Routes.R7.FullSixModePairClassification
import Navier.Routes.R7.FullSixModeReceiverRates
import Navier.Routes.R7.GeneratedSupport
import Navier.Routes.R7.GeneratedSupportStrictGrowth
import Navier.Routes.R7.PhaseSymbol
import Navier.Routes.R7.ScaledTriad
import Navier.Routes.R7.SymmetrizedPhase
import Navier.Routes.R7.SymmetrizedWitness
import Navier.Routes.R7.Triad
import Navier.Routes.R7.WeightedShellTransfer
import Navier.Scaling
import Navier.Transfer.LatticeExtensionTransport
import Navier.Transfer.ScaledPeriodicObstruction
import Navier.Transfer.LinearCarrierObstruction
import Navier.Construction.CS_PotentialSumEnvelope
import Navier.Construction.CS_PotentialSumEnvelopeGrowth
import Navier.Analysis.MildHorizonFreeRestartBarrier
import Navier.Analysis.LinkedBoxX2Carrier
import Navier.Analysis.LinkedBoxX2HvIndependence
import Navier.Analysis.LinkedBoxX2ContRepCarrier
import Navier.Analysis.ContRepPinProdAe
import Navier.Analysis.GalerkinProjectedWeak
import Navier.Analysis.ContinuumResidualBudget
import Navier.Analysis.ContinuationEstimateReference
import Navier.Analysis.ContinuationEstimateProof
import Navier.Analysis.OsgoodUniformBound
import Navier.Analysis.OsgoodDivergenceBridge
import Navier.Analysis.OsgoodEnvelopeTransfer
import Navier.Analysis.OsgoodBlowupRates
import Navier.Construction.BoundedScheduleWitness
import Navier.Construction.HnumFalsification
import Navier.Analysis.BKMEnvBoundedSchedule
import Navier.Analysis.BKMEnvStageZeroDirect

-- Import-closure repair (lane NAVIER-RED-1122, measured at trunk ed32cd8).
-- These ten modules had landed sorry-free with no import leg, so
-- `scripts/AuditAllAxioms.lean` -- which starts from `import Navier` and walks
-- the imported environment -- never censused their declarations, and neither
-- did the raw traces in `Navier/AxiomAudit.lean`.  `tools/module-closure-check.py`
-- reported exactly this set and exited 1; it is now pinned by
-- `tests/test_module_closure_gate.py` inside the battery CI runs.
-- `Navier.Analysis.ContinuousLeiLinFourierEndpointTrace` is reachable through
-- its consumer `ContinuousLeiLinFourierEndpointBarrier` and needs no root leg.
import Navier.AdjointBackpropagation
import Navier.Analysis.ContinuousLeiLinFourierEndpointBarrier
import Navier.Analysis.CrownBridgeReduction
import Navier.Analysis.H3RestartSlice
import Navier.Analysis.MildTimeLeafX1CascadeFalsification
import Navier.Analysis.RestartAgreementOpen
import Navier.Analysis.SourceX1HeatKernelBound
import Navier.Analysis.WienerH3DampedProducer
import Navier.Analysis.WienerH3PieceBalance
import Navier.Transfer.MildSelfMapDefectBudget
import Navier.Transfer.MildSelfMapTransport
-- MATHEXT-1212 (lane BARRIERS-1212): the averaged→true transfer primitive
-- (StructurePersistence), the proved averaged-blowup non-implication, and
-- the forced→unforced twin — formal content of docs/BARRIERS.md §4–§5.
-- Import leg for the carrier-time-continuity obstruction
-- (`Navier/Analysis/CarrierTimeContinuityObstruction.lean`, lane
-- ORC4-EMBER-NAVIER-OPENMATH-1123, 2026-11-23).  It mechanizes the witness cited only in prose
-- at `Analysis.ClassRestartDecomposition` bullet 2, `Analysis.RestartAgreementOpen`'s "why the
-- cheap routes fail (measured, not assumed)" bullet 2 and `Analysis.EnvelopePropagation` §3 rung
-- P1, against ledger `F-026`/`F-027`: a jointly `C^∞`, incompressible, uniformly finite-energy,
-- pointwise right-continuous-at-start evolution whose slices do NOT converge to the initial slice
-- in `L²`.  `tools/module-closure-check.py` refuses a module with no leg into this root.
import Navier.Analysis.TorusHelicityTransport
import Navier.Hopf.Bounds
import Navier.Hopf.Reconnection

-- Umbrella closure for pod modules under Navier/Analysis and Navier/TranscendentPrimeMultiplex.
import Navier.Analysis.ConfinementTwistedFloorHorizonAllDims
import Navier.Analysis.ConfinementTwistedFloorHorizonAllDimsConsumer
import Navier.Analysis.GravitationalCompactionStressEnergy
import Navier.Analysis.GravitationalCompactionStressEnergyConsumer
import Navier.Analysis.MajoranaCurrentCoarseWedge
import Navier.Analysis.MajoranaCurrentCoarseWedgeConsumer
import Navier.Analysis.ObstructionDissolutionBypass
import Navier.Analysis.ObstructionDissolutionBypassConsumer
import Navier.Analysis.PrimalHodgeFreyFoamSharp
import Navier.Analysis.ShearPinHodgeCompassWedge
import Navier.Analysis.ShearPinHodgeCompassWedgeConsumer
import Navier.Analysis.SuperextremalFuzzSharpBounds
import Navier.Analysis.SuperextremalFuzzSharpBoundsConsumer
import Navier.TranscendentPrimeMultiplex
import Navier.Analysis.CarrierTimeContinuityObstruction
import Navier.Hopf.DetectorDiagram
-- Import leg for the Burgers characteristic-fold carrier
-- (`Navier/Routes/RH/CharacteristicFold.lean`, lane RHM-1214-NAVIER, 2026-12-14).
-- It is the scalar-case ramification surface: the characteristic projection
-- `x₀ ↦ x₀ + u₀(x₀)·t`, its stretch `1 + t·u₀'` (the Jacobian whose zero set is
-- the fold locus), the two-sided threshold `t·M⁻ = 1` with `M⁻ = ‖(u₀')⁻‖∞`, the
-- gradient catastrophe along a characteristic, and a computed datum whose first
-- fold time is exactly `2 = 1/‖u₀'‖∞`.  It proves nothing about Navier--Stokes and
-- no in-repo theorem consumes it yet; the leg exists so `tools/module-closure-check.py`,
-- `scripts/AuditAllAxioms.lean` and the Mathlib cache see it rather than leaving an
-- unimported module behind.
import Navier.Routes.RH.CharacteristicFold
-- Import leg for the catastrophe bridge
-- (`Navier/Routes/RH/CatastropheBridge.lean`, lane CATAS-1214-CONNECT, 2026-12-14).
-- It binds the fold carrier to `docs/CATASTROPHE_CONNECTIONS.md`: the cusp
-- discriminant/cardinality package, the exact affine fold `t* = -1/beta = 1/M^-`,
-- the non-degenerate quadratic A_1 instance with its caustic fiber trichotomy, and
-- the computed no-fold zone of the similarity branch (regular for tau > 0; fold
-- curve strictly negative).  It proves nothing about Navier--Stokes; the leg exists
-- so the closure check, axiom auditors and the Mathlib cache see it.
import Navier.Routes.RH.CatastropheBridge
-- CROWNATTACK-1213 (ledger F-027): the restart-depth composition calculus turns the
-- "Schwartz slices do not persist" blocker into a checkable law — depth-uniform
-- averagedness margin iff summable per-step defects (gamma = alpha + beta - alpha beta
-- scalar composition), the harmonic per-step-vs-depth-uniform non-implication, and
-- BudgetPropagationIn for the finiteness class from an L1 rung envelope.
import Navier.Analysis.RestartDepthCalculus
-- CROWNATTACK-1213 (ledger F-026): the full-class weak-strong reduction — a
-- subinterval-relative variable-rate zero-Gronwall engine, the named
-- WeakStrongEnergyEnvelope primitive, and FullClassRestartUniqueness_of_envelope:
-- F-026's residue is exactly the Serrin-form envelope whose continuity leg
-- CarrierTimeContinuityObstruction proves non-structural.
import Navier.Analysis.FullClassWeakStrong
import Navier.Analysis.ClusterCutGap
import Navier.Analysis.ForcingPatternPin
import Navier.Analysis.PeriodicGridPin
import Navier.Analysis.PeriodicWindowPin
import Navier.Analysis.StokesHarmonicForcing
import Navier.ZetaForcing.EpsteinZeta
import Navier.ZetaForcing.FourierLeray
import Navier.ZetaForcing.TriadCancellation
import Navier.ZetaForcing.GalerkinEnergy
import Navier.ZetaForcing.Enstrophy

-- Vortex-collapse layer (lane NVX-1214-COLLIDE, 2026-12-14): the point-vortex
-- carriers and Kirchhoff conserved-quantity core, the complete n = 2 integration
-- with the no-collision-for-n≤2 corollary, the Aref reduced-model collapse ODE,
-- the monopole-dictionary Gauss-law seed, and the negative-temperature (Onsager)
-- log-Hamiltonian unboundedness seed. These are classical vortex-mechanics
-- results (Kirchhoff 1876, Aref 1979, Onsager 1949); none is a Navier–Stokes
-- regularity claim, and the critical-path A--D surfaces do not read them.
import Navier.Vortex.Carriers
import Navier.Vortex.PairIntegration
import Navier.Vortex.ArefCollapse
import Navier.Vortex.GaussLaw
import Navier.Vortex.NegativeTemperature

-- Reconnection bookkeeping seed (lane NVX-1214-RECONN, 2026-12-14): a decidable
-- piecewise-linear linking number with the Hopf pair and unlink pair computed as
-- theorems, the model reconnection exchange (linking −1, circulation preserved),
-- and the analytic Gauss-linking / direction-map seed.  Combinatorial and
-- geometric bookkeeping only; no Navier--Stokes claim.
import Navier.Vortex.ReconnectionSeed
import Navier.Vortex.LinkingGauss

-- Reconnection bookkeeping seed (lane NVX-1214-RECONN, 2026-12-14): a decidable
-- piecewise-linear linking number with the Hopf pair and unlink pair computed as
-- theorems, the model reconnection exchange (linking −1, circulation preserved),
-- and the analytic Gauss-linking / direction-map seed.  Combinatorial and
-- geometric bookkeeping only; no Navier--Stokes claim.
import Navier.Vortex.ReconnectionSeed
import Navier.Vortex.LinkingGauss

import Navier.Analysis.NoisySensorEnergy
import Navier.Analysis.VoronoiVorticityGuard
import Navier.Analysis.HodgeMadelungPrimeArityBoundary
import Navier.Analysis.TorusHodgeModularBKM

/-!
# Navier

Umbrella module for the official A--D surfaces, parabolic and viscosity
covariance, viscosity-one endpoint reductions, critical `L3` scaling,
point-breakdown consumers, vector-calculus and guarded energy-identity leaves,
algebraic scaling facts, frequencywise heat--Leray infrastructure, the R7
symmetrized and recursively generated finite Fourier tests, the envelope-era
datum seed, and raw public axiom audit.
The native construction inhabits the forced whole-space breakdown alternative
C. The unforced global-regularity alternative A remains a distinct open
proposition in `Navier.Problem`.
`Navier.Analysis.RestartDepthCalculus` and
`Navier.Analysis.FullClassWeakStrong` land the CROWNATTACK-1213 reductions of
ledger cells F-027 (restart-depth composition calculus and the per-step-vs-
depth-uniform non-implication) and F-026 (full-class weak-strong uniqueness
reduced to the named energy envelope).
`Navier.Analysis.EnvelopeDatumSeed` lands the datum-level base case of a
bootstrap for the crown's single remaining premise `APrioriIn RegularOnCompacts
h3EnvelopeControl`: for every viscosity and every divergence-free Schwartz
datum the initial-slice envelope budget is finite and equals the datum-profile
weight.  This import establishes nothing for `t > 0` and does not close the
premise; the premise remains open, with the propagation rung of the bootstrap
as what is left crown-wide.
The import legs added above close the audit blind spot measured at trunk
`ed32cd8`: the adjoint-gradient identities, the Fourier-endpoint barrier and its
trace, the crown-bridge reduction, the `H³` restart-slice interface, the
`X¹`-cascade falsification, the restart-agreement opening, the `X¹`-weight
heat-kernel leaf, the damped Wiener `H³` producer and the mild self-map
transport with its defect budget had all landed without an import leg, so this
umbrella -- and with it both axiom auditors -- did not reach their
declarations.
The mathematical conclusions of this module are the imported theorem types.
-/
