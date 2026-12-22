module
public import Init
@[expose] public section
namespace Universal.Motifs
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

/-- Row-major binary masks on a three by three ambient set. Unused labels
have degree zero. The possible deficient vertices are on the row side. -/
def card (x : Nat) := x%2 + x/2%2 + x/4%2
def col (x : Nat) := x%2 + x/8%2 + x/64%2
def active (x : Nat) := if x == 0 then 0 else 1
def leaf (x : Nat) := if x == 1 then 1 else 0
def pairs (x : Nat) := x*(x-1)/2
def weight (x : Nat) := if x == 0 then 1 else x-1

/-- e edges, f charged row leaves, g column leaves, r and c active vertices,
s squares and w the unsigned product of local constant factors. -/
def valid (e f g r c s w : Nat) : Bool :=
  if e == 0 || e+f > 7 || f > 2 || g > 0 then true
  else if f == 0 then
    (e == 4 && r == 2 && c == 2 && s == 1 && w == 1) ||
    (e == 6 && r == 3 && c == 3 && s == 0 && w == 1) ||
    (e == 6 && r+c == 5 && s == 3 && w == 4) ||
    (e == 7 && r == 3 && c == 3 && s == 2 && w == 4)
  else if s > 0 then e+f >= 6
  else f == 2 && ((e == 2 && r == 2 && c == 1) || (e == 4 && r == 3 && c == 2))

def classify (n : Nat) : Bool :=
  let a := card n
  let b := card (n/8)
  let c := card (n/64)
  let x := col n
  let y := col (n/2)
  let z := col (n/4)
  valid (a+b+c) (leaf a+leaf b+leaf c) (leaf x+leaf y+leaf z)
    (active a+active b+active c) (active x+active y+active z)
    (pairs (card (n &&& (n/8)))+pairs (card (n &&& (n/64)))+pairs (card ((n/8) &&& (n/64))))
    (weight a * weight b * weight c * weight x * weight y * weight z)

theorem census : (List.range 512).all classify = true := by decide +kernel

theorem every {n : Nat} (h : n < 512) : classify n = true :=
  (List.all_eq_true.mp census) n (List.mem_range.mpr h)

/-- Any supported row uses two units or has a leaf charge. -/
theorem fits {rows cols edges charges : Nat} (u : 2*rows ≤ edges+charges)
    (v : 2*cols ≤ edges) (w : edges+charges ≤ 7) : rows ≤ 3 ∧ cols ≤ 3 := by omega

