"""Fixed-constant chain of the Alpoge-Buckmaster certificate, verified at
128-bit — no witness data required.

The paper (B.22 + p.69 paragraph) publishes the numeric claims
  c1 >= 50/3,  c0 > 81.64,  c2 > 129,  cL > 98.3,  M < 0.01695,  eps < 0.0075
and the package pins the constants these follow from INSIDE the hypothesis:
  weight w* = 39/50                    CLC:5199   (cell.weightFn_eq)
  coercivity = 3/50                    CLC:5200   (cell.coercivity_eq)
  pinWeight  = 1000                    CLC:5201   (cell.pinWeight_eq)
  rowWeightMax = 400(1 + 2^-18)        CLC:5195   (cell.rowWeightMax_eq)
The formal carriers (ExtendedCertificateData fields) map to the paper's
numbers as:
  cert.coerciveL2   >= sqrt((1+epsSup+epsGradSup/sqrt w)^2/coercivity
                            + ratio/cmu)/sqrt(coercivity)   (CLC:7034)
      >= 1/coercivity                    = 50/3             <-> c1 (B.22 first)
  cert.rowBound     >= sqrt(rowWeightMax/coercivity)        (CLC:2343)
      = sqrt(50/3 * 400(1+2^-18))                          <-> c0 (B.22 third)
  cert.coercivePin  >= sqrt(pinWeight/coercivity)           (CLC:7035)
      = sqrt(1000*50/3)                                    <-> c2 (B.22 second)
  cert.coerciveTotal >= (coerciveL2 + rowBound)/(1-transferLoss),
      transferLoss >= 0, < 1 (CLC:6922-6924)               <-> cL ((7.21))
  cert.supBound < 1/(2*coerciveTotal*supBoundFactor(weight))
      via certificate.small_first (CLC:6944)               <-> M ((7.25))
  cert.sizeBound <= (supBound/2)*sqrt(weight)
      via certificate.small_second (CLC:6946)              <-> eps ((7.26))
supBoundFactor(w) = 1/sqrt(2*pi*(2*sqrt w)) (CertificateChallenge.lean:104)
  = the paper's c_w = (4 pi sqrt w)^{-1/2}, (7.15).
"""
from __future__ import annotations

from fractions import Fraction

from .arbcore import A, Leaf, _span, le, lt

W_STAR = Fraction(39, 50)
COERCIVITY = Fraction(3, 50)
PIN_WEIGHT = Fraction(1000)
ROW_WEIGHT_MAX = Fraction(400) * (1 + Fraction(1, 2 ** 18))

# directed pi enclosure at > 128 bits (arb balls handle the rest):
PI_LO = "3.141592653589793238462643383279502884197"
PI_HI = "3.141592653589793238462643383279502884198"


def sup_bound_factor(w0):
    """supBoundFactor w0 = 1/sqrt(2*pi*(2*sqrt w0)) = (4 pi sqrt w0)^{-1/2}
    (CertificateChallenge.lean:104; the paper's c_w, (7.15)). Sound pi bounds."""
    w = A(w0)
    lo, hi = A(PI_LO), A(PI_HI)
    sw = w.sqrt()
    # 1/sqrt(4*pi*sw): use the LARGER pi for the UPPER radius bound of sqrt,
    # i.e. lower the reciprocal -> enclose both directions.
    return _span(A(1) / (A(4) * hi * sw).sqrt(), A(1) / (A(4) * lo * sw).sqrt())


def chain_values():
    """Data-independent lower/upper ceilings forced by ANY bundle satisfying
    the published structure + the four pinned constants. All inputs exact;
    sqrt/expansion rounding carried by arb balls."""
    cov, w = A(COERCIVITY), A(W_STAR)
    rwm, pw = A(ROW_WEIGHT_MAX), A(PIN_WEIGHT)
    c1 = A(Fraction(1) / Fraction(COERCIVITY))  # exact 1/coercivity = 50/3
    c0 = (rwm / cov).sqrt()              # rowBound   >= sqrt(rwm/cov)
    c2 = (pw / cov).sqrt()               # coercivePin >= sqrt(pw/cov)
    cL = c1 + c0                         # coerciveTotal >= c1 + c0 (TL in [0,1))
    sbf = sup_bound_factor(w)            # c_w
    M_ub = A(1) / (A(2) * cL * sbf)      # supBound ceiling  ((7.25))
    eps_ub = M_ub * w.sqrt() / A(2)      # sizeBound ceiling ((7.26), dropping >=0 terms)
    return {"c1_coerciveL2_lb": c1, "c0_rowBound_lb": c0, "c2_coercivePin_lb": c2,
            "cL_coerciveTotal_lb": cL, "cw_supBoundFactor": sbf,
            "M_supBound_ub": M_ub, "eps_sizeBound_ub": eps_ub}


def check_chain(b=None):
    """Returns the leaf list for the published-constants chain."""
    out = []
    v = chain_values()
    out = []
    c1_rat = Fraction(1) / Fraction(COERCIVITY)      # exact rational 50/3
    ok = c1_rat >= Fraction(50, 3)
    lf = Leaf(name="chain.c1_ge_50over3", relation="le",
              status="PASS" if ok else "FAIL", lhs=A(c1_rat), rhs=A(Fraction(50, 3)),
              margin=A(0), width=A(0),
              note="coerciveL2 >= 1/coercivity = 50/3 exactly (rational, no rounding)")
    out.append(lf)
    out.append(lt("chain.c0_gt_81.64", A(Fraction(8164, 100)), v["c0_rowBound_lb"],
                 note="rowBound > 81.64"))
    out.append(lt("chain.c2_gt_129", A(129), v["c2_coercivePin_lb"],
                 note="coercivePin > 129"))
    out.append(lt("chain.cL_gt_98.3", A(Fraction(983, 10)), v["cL_coerciveTotal_lb"],
                 note="coerciveTotal > 98.3"))
    out.append(lt("chain.M_lt_0.01695", v["M_supBound_ub"], A(Fraction(1695, 100000)),
                 note="supBound < 0.01695"))
    out.append(lt("chain.eps_lt_0.0075", v["eps_sizeBound_ub"], A(Fraction(75, 10000)),
                 note="sizeBound < 0.0075"))
    return out
