import EntangleCert.RatQ
import EntangleCert.ToroidalPPT2
import EntangleCert.NPTBoundEnt
import EntangleCert.ExtendCost
import EntangleCert.SyncNPA
import EntangleCert.NonMarkovGKSL

/-!
# EntangleCert Canonical Golden Vectors (44 Vectors across EN1–EN5 + BUG1a–BUG5b + Pipeline)

Provides:
- 44 exact rational golden vectors spanning all 5 pillars (`EN1a`–`EN5b`), all 10 bug
  witnesses (`BUG1a`–`BUG5b`), boundary sharpness points, and the compositional 5-pillar
  pipeline certificate.
- Constructive inhabitation & parity theorems verified directly inside Lean 4.37.0.
- Pure-Init canonical JSON serializer and FIPS 180-4 SHA-256 hex digest for
  `EmitGoldenVectors.lean` (`artifacts/golden_vectors.json` + `.sha256`).

Pure `Init` (Lean 4.37.0), zero Mathlib, zero `Classical.choice`, zero `sorry`.
-/

namespace EntangleCert
namespace GoldenVectors

open RatQ

/-- Typed classification of each golden vector (keeps `BEq` 100% free of `String.decEq`). -/
inductive VectorKind where
  | positive
  | boundary
  | negative
  | bugWitness
  deriving BEq, DecidableEq

/-- Typed exact value stored in a golden vector before JSON rendering
    (keeps `goldenVectors` 100% free of `toString` / `Classical.choice`). -/
inductive GVVal where
  | rat (q : RatQ)
  | nat (n : Nat)
  | str (s : String)

/-- Single canonical golden vector record for 3-way bit-exact parity
    (Lean `EmitGoldenVectors` ↔ Python/Z3 ↔ Live Operational Oracle). -/
structure GoldenVector where
  id : String
  pillar : String
  kind : VectorKind
  description : String
  expectedValid : Bool
  leanVerdict : Bool
  inputs : List (String × GVVal)
  outputs : List (String × GVVal)

/-- Helper to build an EN1 toroidal + DOC Choi/PPT golden vector directly from Lean evaluators. -/
def mkEN1 (id pillar : String) (kind : VectorKind) (desc : String) (expected : Bool)
    (ad_ij a_ii a_jj d_ii d_jj p_i p_j b_ij kappa : RatQ) : GoldenVector :=
  let verdict := ToroidalPPT2.verifyToroidalPPT2 ad_ij a_ii a_jj d_ii d_jj p_i p_j b_ij kappa
  let res := ToroidalPPT2.toroidalResidual ad_ij p_i p_j kappa
  let sqLhs := sq ad_ij
  let sqRhs := ToroidalPPT2.toroidalSqRhs a_ii a_jj d_ii d_jj kappa
  let choiDet := sub (mul a_ii a_jj) (sq b_ij)
  { id := id, pillar := pillar, kind := kind, description := desc,
    expectedValid := expected, leanVerdict := verdict,
    inputs := [
      ("ad_ij", .rat ad_ij),
      ("a_ii", .rat a_ii),
      ("a_jj", .rat a_jj),
      ("d_ii", .rat d_ii),
      ("d_jj", .rat d_jj),
      ("p_i", .rat p_i),
      ("p_j", .rat p_j),
      ("b_ij", .rat b_ij),
      ("kappa", .rat kappa)
    ],
    outputs := [
      ("toroidal_residual", .rat res),
      ("sq_lhs", .rat sqLhs),
      ("sq_rhs", .rat sqRhs),
      ("choi_det", .rat choiDet)
    ] }

/-- Helper to build an EN2a Werner NPT golden vector directly from Lean evaluators. -/
def mkEN2a (id : String) (kind : VectorKind) (desc : String) (expected : Bool)
    (d : Nat) (alpha beta : RatQ) : GoldenVector :=
  let verdict := NPTBoundEnt.verifyWernerNPT d alpha beta
  let tr := NPTBoundEnt.wernerTrace d alpha beta
  let lamSym := add alpha beta
  let lamAnti := sub alpha beta
  let ptPhi := NPTBoundEnt.wernerPtPhiEig d alpha beta
  let swapP := NPTBoundEnt.wernerSwapParam d alpha beta
  { id := id, pillar := "EN2a", kind := kind, description := desc,
    expectedValid := expected, leanVerdict := verdict,
    inputs := [
      ("d", .nat d),
      ("alpha", .rat alpha),
      ("beta", .rat beta)
    ],
    outputs := [
      ("trace", .rat tr),
      ("lam_sym", .rat lamSym),
      ("lam_anti", .rat lamAnti),
      ("pt_phi_eig", .rat ptPhi),
      ("swap_param", .rat swapP)
    ] }

/-- Helper to build an EN2b 2-qubit PPT Bell-fidelity golden vector directly from Lean evaluators. -/
def mkEN2b (id : String) (kind : VectorKind) (desc : String) (expected : Bool)
    (p0 p1 p2 p3 c : RatQ) : GoldenVector :=
  let verdict := NPTBoundEnt.verifyTwoQubitPPT p0 p1 p2 p3 c
  let fid := NPTBoundEnt.twoQubitBellFidelity p0 p3 c
  let pptDet := sub (mul p1 p2) (sq c)
  let tr := add (add p0 p1) (add p2 p3)
  { id := id, pillar := "EN2b", kind := kind, description := desc,
    expectedValid := expected, leanVerdict := verdict,
    inputs := [
      ("p0", .rat p0),
      ("p1", .rat p1),
      ("p2", .rat p2),
      ("p3", .rat p3),
      ("c", .rat c)
    ],
    outputs := [
      ("trace", .rat tr),
      ("ppt_det", .rat pptDet),
      ("bell_fidelity", .rat fid)
    ] }

/-- Helper to build an EN3 PPT cost / 2-extendibility monogamy golden vector. -/
def mkEN3 (id pillar : String) (kind : VectorKind) (desc : String) (expected : Bool)
    (trCur trNext bellFidelity : RatQ) : GoldenVector :=
  let cert : ExtendCost.ExtendCostCert := { trCur := trCur, trNext := trNext, bellFidelity := bellFidelity }
  let verdict := ExtendCost.verifyExtendCost cert
  let trDrop := sub trCur trNext
  let monoSlack := sub (mkQ 3 4) bellFidelity
  { id := id, pillar := pillar, kind := kind, description := desc,
    expectedValid := expected, leanVerdict := verdict,
    inputs := [
      ("tr_cur", .rat trCur),
      ("tr_next", .rat trNext),
      ("bell_fidelity", .rat bellFidelity)
    ],
    outputs := [
      ("tr_drop", .rat trDrop),
      ("monogamy_slack", .rat monoSlack)
    ] }

/-- Helper to build an EN4 CHSH NPA / threshold-mixing golden vector. -/
def mkEN4 (id pillar : String) (kind : VectorKind) (desc : String) (expected : Bool)
    (e00 e01 e10 e11 omega theta : RatQ) : GoldenVector :=
  let cert : SyncNPA.SyncNPACert :=
    { e00 := e00, e01 := e01, e10 := e10, e11 := e11, omega := omega, theta := theta }
  let verdict := SyncNPA.verifySyncNPA cert
  let b := SyncNPA.chshVal e00 e01 e10 e11
  let bSq := sq b
  let sosGap := sub (ofInt 4) (mul half bSq)
  let omegaPrime := SyncNPA.thresholdMix omega theta
  { id := id, pillar := pillar, kind := kind, description := desc,
    expectedValid := expected, leanVerdict := verdict,
    inputs := [
      ("e00", .rat e00),
      ("e01", .rat e01),
      ("e10", .rat e10),
      ("e11", .rat e11),
      ("omega", .rat omega),
      ("theta", .rat theta)
    ],
    outputs := [
      ("chsh_b", .rat b),
      ("chsh_b_sq", .rat bSq),
      ("chsh_sos_gap", .rat sosGap),
      ("omega_prime", .rat omegaPrime)
    ] }

/-- Helper to build an EN5a witness normalization / RHP golden vector. -/
def mkEN5a (id : String) (kind : VectorKind) (desc : String) (expected : Bool)
    (c0 c1 w0 w1 lamMin lamMax : RatQ) : GoldenVector :=
  let ok := leB lamMin lamMax && leB lamMin w0 && leB w0 lamMax &&
            leB lamMin w1 && leB w1 lamMax
  let lhs := mul (ofInt (-2)) (add (mul c0 w0) (mul c1 w1))
  let span := NonMarkovGKSL.wSpan lamMin lamMax
  let rhs := mul span (add (abs c0) (abs c1))
  let rhpRhs := sub (add (abs c0) (abs c1)) (add c0 c1)
  { id := id, pillar := "EN5a", kind := kind, description := desc,
    expectedValid := expected, leanVerdict := ok,
    inputs := [
      ("c0", .rat c0),
      ("c1", .rat c1),
      ("w0", .rat w0),
      ("w1", .rat w1),
      ("lam_min", .rat lamMin),
      ("lam_max", .rat lamMax)
    ],
    outputs := [
      ("witness_lhs", .rat lhs),
      ("span", .rat span),
      ("geo_rhs", .rat rhs),
      ("rhp_rhs", .rat rhpRhs)
    ] }

/-- Helper to build an EN5b qubit GKSL Kossakowski physicality golden vector. -/
def mkEN5b (id : String) (kind : VectorKind) (desc : String) (expected : Bool)
    (g1 gp gphi lamMin lamMax x1 y1 x2 y2 x3 y3 : RatQ) : GoldenVector :=
  let cert : NonMarkovGKSL.NonMarkovGKSLCert :=
    { g1 := g1, gp := gp, gphi := gphi, lamMin := lamMin, lamMax := lamMax }
  let verdict := NonMarkovGKSL.verifyNonMarkovGKSL cert
  let qVal := NonMarkovGKSL.qubitKossakowskiQuad g1 gp gphi x1 y1 x2 y2 x3 y3
  let sosVal := NonMarkovGKSL.qubitKossakowskiSOS g1 gp gphi x1 y1 x2 y2 x3 y3
  { id := id, pillar := "EN5b", kind := kind, description := desc,
    expectedValid := expected, leanVerdict := verdict,
    inputs := [
      ("g1", .rat g1),
      ("gp", .rat gp),
      ("gphi", .rat gphi),
      ("lam_min", .rat lamMin),
      ("lam_max", .rat lamMax),
      ("x1", .rat x1),
      ("y1", .rat y1),
      ("x2", .rat x2),
      ("y2", .rat y2),
      ("x3", .rat x3),
      ("y3", .rat y3)
    ],
    outputs := [
      ("kossakowski_quad", .rat qVal),
      ("kossakowski_sos", .rat sosVal)
    ] }

/-- Canonical 5-pillar compositional pipeline certificate (inhabitation witness). -/
def canonicalPipelineCert : NonMarkovGKSL.EntanglePipelineCert :=
  { ad_ij := mkQ 12 25, a_ii := mkQ 2 5, a_jj := mkQ 2 5,
    d_ii := mkQ 2 5, d_jj := mkQ 2 5, p_i := mkQ 2 5, p_j := mkQ 2 5,
    b_ij := mkQ 2 5, kappa := one,
    wernerDim := 8, wernerAlpha := mkQ 47 2960, wernerBeta := mkQ (-6) 2960,
    q2p0 := mkQ 1 4, q2p1 := mkQ 1 4, q2p2 := mkQ 1 4, q2p3 := mkQ 1 4, q2c := mkQ 1 4,
    en3 := { trCur := one, trNext := one, bellFidelity := mkQ 5 8 },
    en4 := { e00 := mkQ 7 10, e01 := mkQ 7 10, e10 := mkQ 7 10, e11 := mkQ (-7) 10,
             omega := mkQ 3 4, theta := mkQ 3 5 },
    en5 := { g1 := mkQ 1 5, gp := mkQ 1 20, gphi := mkQ 2 5, lamMin := zero, lamMax := one } }

/-- All 44 canonical `EntangleCert` golden vectors. -/
def goldenVectors : List GoldenVector := [
  -- === Pillar EN1: Toroidal PPT^2 & DOC Choi/PPT (8 vectors) ===
  mkEN1 "GV-01" "EN1a" .positive "Remark 1 d=4 rank-1 kappa=1 passes (L_01 = 4/25 >= 0)" true
    (mkQ 12 25) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) one,
  mkEN1 "GV-02" "EN1b" .bugWitness "BUG1a: Remark 1 d=4 fails universal m=2 (L_01 = -4/25 < 0)" false
    (mkQ 12 25) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (ofInt 2),
  mkEN1 "GV-03" "EN1b" .bugWitness "BUG1b: Over-coherent B_01=3/5 breaks Choi/PPT PSD (det = -1/5 < 0)" false
    (mkQ 12 25) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 2 5) (mkQ 3 5) one,
  mkEN1 "GV-04" "EN1a" .boundary "Exact boundary L_ij = 0 with AD_ij = 2*kappa*p_i*p_j = 1/2" true
    half half half half half half half half one,
  mkEN1 "GV-05" "EN1a" .positive "Depolarizing d=2 toroidal pair passes universal m=2 (AD=1/2, p=1/4)" true
    half (mkQ 1 4) (mkQ 1 4) (mkQ 1 4) (mkQ 1 4) (mkQ 1 4) (mkQ 1 4) (mkQ 1 8) (ofInt 2),
  mkEN1 "GV-06" "EN1a" .positive "Asymmetric diagonal toroidal pair (a_ii=1/2, d_ii=1/8, p_i=1/4; a_jj=1/3, d_jj=1/3, p_j=1/3)" true
    (mkQ 1 3) half (mkQ 1 3) (mkQ 1 8) (mkQ 1 3) (mkQ 1 4) (mkQ 1 3) (mkQ 1 4) one,
  mkEN1 "GV-07" "EN1a" .negative "Tight below-boundary AD_ij = 49/100 < 1/2 fails kappa=1" false
    (mkQ 49 100) half half half half half half (mkQ 1 4) one,
  mkEN1 "GV-08" "EN1b" .boundary "Zero coherence B_ij = 0 on boundary Choi/PPT block" true
    (mkQ 1 2) (mkQ 1 3) (mkQ 1 3) (mkQ 1 3) (mkQ 1 3) (mkQ 1 3) (mkQ 1 3) zero (mkQ 3 2),

  -- === Pillar EN2: NPT Bound Entanglement & 2-Qubit PPT Fidelity (12 vectors) ===
  mkEN2a "GV-09" .positive "Werner d=3 Theorem 2 witness (2I - SWAP)/15 (p = 1/5 > 0)" true
    3 (mkQ 2 15) (mkQ (-1) 15),
  mkEN2a "GV-10" .positive "Werner d=4 NPT witness (3I - SWAP)/44" true
    4 (mkQ 3 44) (mkQ (-1) 44),
  mkEN2a "GV-11" .positive "Werner d=8 Theorem 2 witness (47I - 6SWAP)/2960" true
    8 (mkQ 47 2960) (mkQ (-6) 2960),
  mkEN2a "GV-12" .positive "Werner d=16 parametric NPT witness (15I - SWAP)/3824" true
    16 (mkQ 15 3824) (mkQ (-1) 3824),
  mkEN2a "GV-13" .positive "Werner d=128 parametric Theorem 2 witness (127I - SWAP)/2080640" true
    128 (mkQ 127 2080640) (mkQ (-1) 2080640),
  mkEN2a "GV-14" .bugWitness "BUG2a: Separable d=8 Werner (47I + 6SWAP)/3056 rejected (p < 0)" false
    8 (mkQ 47 3056) (mkQ 6 3056),
  mkEN2a "GV-15" .negative "Werner d=2 rejected by d >= 3 guard (even if NPT)" false
    2 (mkQ 1 2) (mkQ (-1) 2),
  mkEN2a "GV-16" .negative "Non-PSD d=3 Werner with beta < -alpha rejected" false
    3 (mkQ 1 6) (mkQ (-1) 2),
  mkEN2b "GV-17" .boundary "2-qubit PPT maximally Bell-correlated boundary F = 1/2 (p=1/4 each, c=1/4)" true
    (mkQ 1 4) (mkQ 1 4) (mkQ 1 4) (mkQ 1 4) (mkQ 1 4),
  mkEN2b "GV-18" .bugWitness "BUG2b: NPT isotropic 2-qubit state F = 5/8 > 1/2 fails PPT (c^2 > p1*p2)" false
    (mkQ 3 8) (mkQ 1 8) (mkQ 1 8) (mkQ 3 8) (mkQ 1 4),
  mkEN2b "GV-19" .positive "2-qubit separable classical product state F = 1/4 <= 1/2" true
    (mkQ 1 4) (mkQ 1 4) (mkQ 1 4) (mkQ 1 4) zero,
  mkEN2b "GV-20" .negative "2-qubit unnormalized trace = 9/8 != 1 rejected" false
    (mkQ 3 8) (mkQ 1 4) (mkQ 1 4) (mkQ 1 4) zero,

  -- === Pillar EN3: PPT Entanglement-Cost Termination & 2-Extendibility Monogamy (8 vectors) ===
  mkEN3 "GV-21" "EN3a" .boundary "Two-qutrit PPT cost exact plateau Tr(M_k) = Tr(M_{k+1}) = 1" true
    one one (mkQ 1 2),
  mkEN3 "GV-22" "EN3a" .positive "Monotone PPT cost descent Tr(M_0)=1 -> Tr(M_1)=8/9" true
    one (mkQ 8 9) (mkQ 5 8),
  mkEN3 "GV-23" "EN3a" .bugWitness "BUG3a: Non-monotone trace increase Tr_next=10/9 > Tr_cur=1 rejected" false
    one (mkQ 10 9) (mkQ 1 2),
  mkEN3 "GV-24" "EN3b" .positive "Remark 1 isotropic 2-extendible entangled witness F = 5/8 in (1/2, 3/4]" true
    one one (mkQ 5 8),
  mkEN3 "GV-25" "EN3b" .boundary "Sharp 2-extendibility monogamy ceiling F = 3/4 (u* = (2,0,0,0,0,1,1,0))" true
    one one (mkQ 3 4),
  mkEN3 "GV-26" "EN3b" .bugWitness "BUG3b: Pure Bell state F = 1 > 3/4 violates 2-extendibility monogamy" false
    one one one,
  mkEN3 "GV-27" "EN3b" .negative "Just above monogamy ceiling F = 751/1000 > 3/4 rejected" false
    one one (mkQ 751 1000),
  mkEN3 "GV-28" "EN3b" .negative "Negative fidelity F = -1/100 rejected fail-closed" false
    one one (mkQ (-1) 100),

  -- === Pillar EN4: Synchronous NPA Nonlocality & Threshold Mixing (8 vectors) ===
  mkEN4 "GV-29" "EN4a" .positive "Rational quantum CHSH witness B = 14/5 (B^2 = 196/25 <= 8) with theta = 3/5" true
    (mkQ 7 10) (mkQ 7 10) (mkQ 7 10) (mkQ (-7) 10) (mkQ 3 4) (mkQ 3 5),
  mkEN4 "GV-30" "EN4a" .positive "Classical CHSH LHV vertex B = 2 (B^2 = 4 <= 8) with theta = 1/2" true
    one one zero zero (mkQ 3 4) half,
  mkEN4 "GV-31" "EN4a" .positive "Tight rational Tsirelson approximant e = 707/1000 (B = 1414/500, B^2 < 8)" true
    (mkQ 707 1000) (mkQ 707 1000) (mkQ 707 1000) (mkQ (-707) 1000) (mkQ 4 5) (mkQ 3 4),
  mkEN4 "GV-32" "EN4a" .bugWitness "BUG4a: Popescu-Rohrlich box B = 4 (B^2 = 16 > 8, SOS gap = -4 < 0) rejected" false
    one one one (neg one) (mkQ 3 4) half,
  mkEN4 "GV-33" "EN4a" .negative "Super-Tsirelson rational correlator e = 71/100 (B = 71/25, B^2 > 8) rejected" false
    (mkQ 71 100) (mkQ 71 100) (mkQ 71 100) (mkQ (-71) 100) half half,
  mkEN4 "GV-34" "EN4b" .positive "Low-threshold mixing theta = 1/4 < 1/2, omega = 1/3 > theta -> omega' = 5/9 > 1/2" true
    (mkQ 7 10) (mkQ 7 10) (mkQ 7 10) (mkQ (-7) 10) (mkQ 1 3) (mkQ 1 4),
  mkEN4 "GV-35" "EN4b" .boundary "Low-threshold boundary theta = 1/4, omega = 1 -> omega' = 1 (vs BUG4b high-branch = 2)" true
    (mkQ 7 10) (mkQ 7 10) (mkQ 7 10) (mkQ (-7) 10) one (mkQ 1 4),
  mkEN4 "GV-36" "EN4b" .bugWitness "BUG4b: Out-of-simplex probability omega = 2 > 1 rejected" false
    (mkQ 7 10) (mkQ 7 10) (mkQ 7 10) (mkQ (-7) 10) two (mkQ 1 4),

  -- === Pillar EN5: Non-Markovianity Witness Bounds & GKSL Kossakowski Physicality (8 vectors) ===
  mkEN5a "GV-37" .positive "Normalized POVM witness w=(1,0) on amplitude-damping mode c=(-1/2,1/2)" true
    (mkQ (-1) 2) half one zero zero one,
  mkEN5a "GV-38" .boundary "Shifted symmetric witness w=(1/2,-1/2) with span [-1/2, 1/2]" true
    (mkQ (-1) 4) (mkQ 1 4) half (mkQ (-1) 2) (mkQ (-1) 2) half,
  mkEN5a "GV-39" .bugWitness "BUG5a: Unnormalized witness w=(2,0) exceeding lam_max=1 rejected" false
    (mkQ (-1) 2) half two zero zero one,
  mkEN5b "GV-40" .positive "Physical qubit GKSL (g1=1/5, gp=1/20, gphi=2/5) certified PSD" true
    (mkQ 1 5) (mkQ 1 20) (mkQ 2 5) zero one one zero zero one zero zero,
  mkEN5b "GV-41" .boundary "Non-heating boundary (g1=1/5, gp=0, gphi=2/5) attains exact 0 on (x1=1,y2=1)" true
    (mkQ 1 5) zero (mkQ 2 5) zero one one zero zero one zero zero,
  mkEN5b "GV-42" .bugWitness "BUG5b: Non-physical regression gp=-1/100 refuted with -1/50 < 0 on (x1=1,y2=1)" false
    (mkQ 1 5) (mkQ (-1) 100) (mkQ 2 5) zero one one zero zero one zero zero,
  mkEN5b "GV-43" .negative "Negative dephasing gphi = -1/1000 rejected with negative quadratic on x3=1" false
    (mkQ 1 5) (mkQ 1 20) (mkQ (-1) 1000) zero one zero zero zero zero one zero,
  { id := "GV-44", pillar := "PIPELINE", kind := .positive,
    description := "Compositional 5-pillar EN1-EN5 pipeline certificate inhabitation witness",
    expectedValid := true,
    leanVerdict := NonMarkovGKSL.verifyEntanglePipeline canonicalPipelineCert,
    inputs := [
      ("en1_ad_ij", .str "12/25"), ("en1_kappa", .str "1"),
      ("en2_d", .str "8"), ("en2_alpha", .str "47/2960"), ("en2_beta", .str "-6/2960"),
      ("en3_bell_fidelity", .str "5/8"),
      ("en4_e00", .str "7/10"), ("en4_omega", .str "3/4"), ("en4_theta", .str "3/5"),
      ("en5_g1", .str "1/5"), ("en5_gp", .str "1/20"), ("en5_gphi", .str "2/5")
    ],
    outputs := [
      ("pipeline_valid", .str (if NonMarkovGKSL.verifyEntanglePipeline canonicalPipelineCert then "true" else "false"))
    ] }
]

/-- Exact vector count theorem (`44 ≥ 40`). -/
theorem golden_vectors_count_eq : goldenVectors.length = 44 := rfl

theorem golden_vectors_count_ge_40 : 40 ≤ goldenVectors.length := by decide

/-- Every single golden vector's Lean verdict matches its expected ground-truth validity. -/
theorem golden_vectors_all_match_expected :
    goldenVectors.all (fun v => v.leanVerdict == v.expectedValid) = true := by decide

/-- Constructive inhabitation of the compositional 5-pillar pipeline gate. -/
theorem golden_pipeline_inhabited :
    NonMarkovGKSL.verifyEntanglePipeline canonicalPipelineCert = true := by decide

/-- All 10 bug witnesses (`BUG1a`–`BUG5b`) are rejected fail-closed in `goldenVectors`. -/
theorem golden_all_bug_witnesses_rejected :
    (goldenVectors.filter (fun v => v.kind == .bugWitness)).length = 10 ∧
    (goldenVectors.filter (fun v => v.kind == .bugWitness)).all (fun v => !v.leanVerdict) = true := by
  decide

/-! ### Pure-Init Canonical JSON Serializer -/

private def renderKind : VectorKind → String
  | .positive => "positive"
  | .boundary => "boundary"
  | .negative => "negative"
  | .bugWitness => "bug_witness"

private def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else acc.push c) ""

private def renderVal : GVVal → String
  | .rat q => toFracString q
  | .nat n => toString n
  | .str s => s

private def renderPairs (pairs : List (String × GVVal)) : String :=
  let items := pairs.map (fun (k, v) => "\"" ++ jsonEscape k ++ "\": \"" ++ jsonEscape (renderVal v) ++ "\"")
  "{" ++ String.intercalate ", " items ++ "}"

private def renderVector (v : GoldenVector) : String :=
  "    {\n" ++
  "      \"id\": \"" ++ jsonEscape v.id ++ "\",\n" ++
  "      \"pillar\": \"" ++ jsonEscape v.pillar ++ "\",\n" ++
  "      \"kind\": \"" ++ renderKind v.kind ++ "\",\n" ++
  "      \"description\": \"" ++ jsonEscape v.description ++ "\",\n" ++
  "      \"expected_valid\": " ++ (if v.expectedValid then "true" else "false") ++ ",\n" ++
  "      \"lean_verdict\": " ++ (if v.leanVerdict then "true" else "false") ++ ",\n" ++
  "      \"inputs\": " ++ renderPairs v.inputs ++ ",\n" ++
  "      \"outputs\": " ++ renderPairs v.outputs ++ "\n" ++
  "    }"

/-- Deterministic canonical LF JSON payload for `artifacts/golden_vectors.json`. -/
def renderGoldenVectorsJson : String :=
  let body := String.intercalate ",\n" (goldenVectors.map renderVector)
  "{\n" ++
  "  \"schema\": \"entanglecert-golden-vectors-v1\",\n" ++
  "  \"toolchain\": \"leanprover/lean4:v4.37.0\",\n" ++
  "  \"vector_count\": " ++ toString goldenVectors.length ++ ",\n" ++
  "  \"vectors\": [\n" ++
  body ++ "\n" ++
  "  ]\n" ++
  "}\n"

/-! ### Pure-Init FIPS 180-4 SHA-256 Digest -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def readBE32 (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (bs.get! off).toUInt32
  let b1 := (bs.get! (off + 1)).toUInt32
  let b2 := (bs.get! (off + 2)).toUInt32
  let b3 := (bs.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def padSha256 (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := (msg.size.toUInt64) * 8
  let mut out := msg.push 0x80
  while out.size % 64 != 56 do
    out := out.push 0x00
  for i in [0:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    out := out.push (((bitLen >>> shift) &&& 0xff).toUInt8)
  return out

private def hexDigit (n : UInt32) : Char :=
  match n.toNat with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def u32ToHex (x : UInt32) : String := Id.run do
  let mut s := ""
  for i in [0:8] do
    let shift : UInt32 := ((7 - i) * 4).toUInt32
    s := s.push (hexDigit ((x >>> shift) &&& 0xf))
  return s

/-- Exact lowercase 64-char SHA-256 hex digest of a UTF-8 string. -/
def sha256String (s : String) : String := Id.run do
  let padded := padSha256 s.toUTF8
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let numBlocks := padded.size / 64
  for blk in [0:numBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      w := w.set! i (readBE32 padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7
    for i in [0:64] do
      let S1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + S1 + ch + sha256K[i]! + w[i]!
      let S0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := S0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h
  return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
         u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

end GoldenVectors
end EntangleCert
