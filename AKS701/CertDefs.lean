import Mathlib.Data.Nat.Basic

/-! Pure integer verifier for the seven-ninths potential.
CertLog, CertTools, CertPlane and CertCorner interpret the arithmetic
over the reals. CertInterp and CertCover prove coverage. No generated
tangent parameter is trusted. -/
namespace AKS701.Law.Cert

def M : ℕ := 4503599627370496
def Q : ℕ := 20282409603651670423947251286016
def L : ℕ := 14058695026460795937743942824837
def U : ℕ := 14058695036602000739569778036812
def num (a b : ℕ) := 2*Q*(45045*a*b^14 + 15015*a^3*b^12 +
    9009*a^5*b^10 + 6435*a^7*b^8 + 5005*a^9*b^6 + 4095*a^11*b^4 +
    3465*a^13*b^2 + 3003*a^15)
def den (b : ℕ) := 45045*b^15
def series (a b : ℕ) := num a b / den b
def shift (i : ℕ) := 103 - i.log2
def red (i : ℕ) := 2^shift i * i
def good (i : ℕ) : Bool := Q ≤ 2*red i && red i ≤ Q
def remLog (i : ℕ) := series (Q-red i) (Q+red i)
def lo (i : ℕ) := shift i * L + remLog i
def pad (i : ℕ) := (Q-red i)/10000000+3
def hi (i : ℕ) := shift i * U + remLog i + pad i

structure Witness where
  g : ℕ
  z : ℕ
  w : ℕ
  c : ℕ
  e : ℕ
  f : ℕ
  l : ℕ

def slopeOK (c e g : ℕ) : Bool :=
  4*7^7*8^7*g^9 ≤ 9^9*(8*c+120*Q+3*g)^7*e^2
def ok (r : Witness) : Bool :=
  good r.z && good (Q-r.z) && good r.w && good (Q-r.w) && good (r.w-r.z) &&
  r.z ≤ Q && r.w ≤ Q && slopeOK r.c r.e r.g && slopeOK r.f r.l r.g && 0 < r.g

def nH (z i : ℕ) := i*hi z+z*Q-i*Q
def nX (z i : ℕ) := i*Q+z^2-2*i*z
def nR (z c e i : ℕ) := e*Q^2 + c*nX z i
def nB (z i : ℕ) := i*(Q^3+4*z^3)+4*Q*z^3 - (6*i*Q*z^2+3*z^4)
def nT (r : Witness) (i j : ℕ) :=
  Q*(nR r.z r.c r.e (i-j)+nR r.w r.f r.l (i+j)+
     Q*(65*nH r.z (i-j)+15*nH (Q-r.z) (Q-(i-j))+
        15*nH r.w (i+j)+65*nH (Q-r.w) (Q-(i+j))+50*nH (r.w-r.z) (2*j)))+
  4*(nB r.z (i-j)+nB r.w (i+j))

def posK (i : ℕ) := 65*(i*lo i+(Q-i)*lo (Q-i))*Q^2+4*(i*(Q-i))^2
def negK (i j : ℕ) := (11*i*(Q-i)+50*j*U)*Q^2
def nK (i j : ℕ) := posK i-negK i j
def cmp (i k g u : ℕ) : Bool :=
  (u^2*10000^2+6*9344^2*g*k*(i*(Q-i))*Q)^9 ≤
    (16*9344^2*g*k)^9*(i*(Q-i))^7*Q^13
def corner (r : Witness) (i j : ℕ) : Bool :=
  j ≤ i && i+j ≤ Q && good i && good (Q-i) && negK i j ≤ posK i &&
  cmp i (nK i j) r.g (nT r i j)

inductive Cover where
  | leaf (r : Witness)
  | vert (m : ℕ) (l r : Cover)
  | horiz (m : ℕ) (l r : Cover)

def atPair (r : Witness) (i s : ℕ) : Bool := corner r (i*M) (i*s)
def boxOK (r : Witness) (i j s t : ℕ) : Bool :=
  ok r && atPair r i s && atPair r i t && atPair r j s && atPair r j t

def run (i j s t : ℕ) : Cover → Bool
  | .leaf r => boxOK r i j s t
  | .vert m l r => run i m s t l && run m j s t r
  | .horiz m l r => run i j s m l && run i j m t r

end AKS701.Law.Cert
