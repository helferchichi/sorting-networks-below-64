import AKS701.CertDefs

/-! Natural-number verifier. A box carries two lower bounds on the prices
of blocked flips, and one common plane for the four memory vertices. -/
namespace AKS701.Law.Two.Cert
open AKS701.Law.Cert (Q M good nH nX nR nB lo U)

structure Witness where
  g : ℕ
  z : ℕ
  w : ℕ
  c : ℕ
  e : ℕ
  f : ℕ
  l : ℕ
  left : ℕ
  right : ℕ

def slopeOK (c e g : ℕ) : Bool :=
  27*125^3*g^4 ≤ 256*(125*c+44250*Q+12*g)^3*e
def ok (r : Witness) : Bool :=
  good r.z && good (Q-r.z) && good r.w && good (Q-r.w) && good (r.w-r.z) &&
  r.z ≤ Q && r.w ≤ Q && slopeOK r.c r.e r.g && slopeOK r.f r.l r.g && 0 < r.g

def nT (r : Witness) (i j : ℕ) :=
  Q*(nR r.z r.c r.e (i-j)+nR r.w r.f r.l (i+j)+
     Q*(703*nH r.z (i-j)+203*nH (Q-r.z) (Q-(i-j))+
        203*nH r.w (i+j)+703*nH (Q-r.w) (Q-(i+j))+500*nH (r.w-r.z) (2*j)))+
  48*(nB r.z (i-j)+nB r.w (i+j))

def posK (i j : ℕ) := 25*(703*(i*lo i+(Q-i)*lo (Q-i))*Q^2+48*(i*(Q-i))^2)+
  18*min (25*j*Q) (16*(i*(Q-i)))*Q^2
def negK (i j : ℕ) := 25*(306*i*(Q-i)+500*j*U)*Q^2
def cmp (i k g u : ℕ) : Bool :=
  (5*u^2*10000^2+192*9327^2*g*k*(i*(Q-i))*Q)^4 ≤
    (2000*9327^2*g*k)^4*(i*(Q-i))^3*Q^6
def vertex (r : Witness) (i j x y : ℕ) : Bool :=
  let v := (r.left*x+r.right*y)*Q
  let k := negK i j + 250*v
  let u := 25*nT r i j + 18*(x+y)*Q^2 - 500*v
  k ≤ posK i j && cmp i (posK i j-k) r.g u
def corner (r : Witness) (i j : ℕ) : Bool :=
  let x := 16*nX r.z (i-j)
  let y := 16*nX r.w (i+j)
  j ≤ i && i+j ≤ Q && good i && good (Q-i) &&
    vertex r i j 0 0 && vertex r i j x 0 && vertex r i j 0 y && vertex r i j x y

inductive Cover where
  | leaf (r : Witness)
  | vert (m : ℕ) (l r : Cover)
  | horiz (m : ℕ) (l r : Cover)

def atPair (r : Witness) (i s : ℕ) : Bool := corner r (i*M) (i*s)
def tags (r : Witness) (i s : ℕ) : Bool :=
  i ≤ M && r.left*(2*Q+i*s) ≤ 2*Q*i*s+2*r.left*i*M && r.right*(2*M+s) ≤ 2*Q*s
def boxOK (r : Witness) (i j s t : ℕ) : Bool :=
  tags r i s && ok r && atPair r i s && atPair r i t && atPair r j s && atPair r j t

def run (i j s t : ℕ) : Cover → Bool
  | .leaf r => boxOK r i j s t
  | .vert m l r => run i m s t l && run m j s t r
  | .horiz m l r => run i j s m l && run i j m t r

end AKS701.Law.Two.Cert
