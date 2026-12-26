import AKS701.TwoDefs

/-!
# Arithmetic verifier for the separated endpoints

A leaf has one witness for both faces, or two independent witnesses.
The lower face has right memory zero. The upper face uses the tangent
upper bound from its own witness. The last convex combination is taken
only AFTER eliminating both support multipliers.
-/
namespace AKS701.Law.Two.Sharp.Cert
open AKS701.Law.Cert (Q M good nX)
open AKS701.Law.Two.Cert (Witness nT posK negK ok tags)

def cmp (i k g u : ℕ) : Bool :=
  (5*u^2*31250000^2+192*29144819^2*g*k*(i*(Q-i))*Q)^4 ≤
    (2000*29144819^2*g*k)^4*(i*(Q-i))^3*Q^6
def vertex (r : Witness) (i j x y : ℕ) : Bool :=
  let v := (r.left*x+r.right*y)*Q
  let k := negK i j + 250*v
  let u := 25*nT r i j + 18*(x+y)*Q^2 - 500*v
  k ≤ posK i j && cmp i (posK i j-k) r.g u
def rim (r : Witness) (top : Bool) (i j : ℕ) : Bool :=
  let x := 16*nX r.z (i-j)
  let y := if top then 16*nX r.w (i+j) else 0
  j ≤ i && i+j ≤ Q && good i && good (Q-i) &&
    vertex r i j 0 y && vertex r i j x y

inductive Cover where
  | leaf (r : Witness)
  | pair (r w : Witness)
  | vert (m : ℕ) (l r : Cover)
  | horiz (m : ℕ) (l r : Cover)

def atPair (r : Witness) (top : Bool) (i s : ℕ) : Bool := rim r top (i*M) (i*s)
def sideOK (r : Witness) (top : Bool) (i j s t : ℕ) : Bool :=
  tags r i s && ok r && atPair r top i s && atPair r top i t &&
    atPair r top j s && atPair r top j t

def run (i j s t : ℕ) : Cover → Bool
  | .leaf r => sideOK r false i j s t && sideOK r true i j s t
  | .pair r w => sideOK r false i j s t && sideOK w true i j s t
  | .vert m l r => run i m s t l && run m j s t r
  | .horiz m l r => run i j s m l && run i j m t r

end AKS701.Law.Two.Sharp.Cert
