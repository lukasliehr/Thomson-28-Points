module
public import T28.GenCheck

/-! # A finished state is the hull of a number `F`

`F` has the bytes `8 a, 8 b, 8 c` of its 52 faces `a b c`. Every face starts with its smallest label, and the numbers `32 b + a` increase.
Then `F` is compared with the state by 52 look-ups, and a further test `H F D` is applied to `F` and the data `D`.
The meaning is proved in `T28/GenNine.lean`. -/

@[expose] public noncomputable section
namespace T28.Gen
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-- one face `f`; `p` is the number `8 (32 b + a)` of the face before -/
def nine1 (w f p : Nat) (k : Nat → Bool) : Bool :=
  and (Nat.beq (Nat.land f 460551) 0) (and (Nat.ble 524288 f) (force (Nat.land f 255) fun a => force (Nat.land (f >>' 8) 255) fun b =>
    force (f >>' 16) fun c => and (Nat.blt a b) (and (Nat.blt a c) (force (32 *' b +' a) fun q =>
      and (Nat.blt p q) (and (Nat.beq (Nat.land (w >>' q) 255) c) (k q))))))
def nines (w : Nat) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ p => Nat.blt p 7424) (fun _ ih F p =>
    force (Nat.land F 16777215) fun f => nine1 w f p fun q => force (F >>' 24) fun F' => ih F' q) n
def nineJ (H : Nat → Nat → Bool) : List Nat → Nat → Bool
  | [F, D], w => and (nines w 52 F 255) (H F D)
  | _, _ => false

end T28.Gen
