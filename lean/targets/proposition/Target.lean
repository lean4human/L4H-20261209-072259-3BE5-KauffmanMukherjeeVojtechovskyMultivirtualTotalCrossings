import Mathlib.Data.List.Basic

/-- The sign at a classical crossing is the orientation of the over/under tangent pair.
A virtual crossing has a fixed type from the label set. -/
inductive MVCrossingKind where
  | classical (positive : Bool)
  | virtual (label : Nat)
  deriving DecidableEq, Inhabited

/-- One passage through a crossing. The first branch is the overpass at a classical
crossing and the first tangent in the positively ordered pair at a virtual crossing. -/
structure MVPassage where
  crossing : Nat
  kind : MVCrossingKind
  first : Bool
  deriving DecidableEq, Inhabited

abbrev MVWord := List MVPassage

def MVPassage.orderedPositively (p : MVPassage) : Bool :=
  match p.kind with
  | .classical positive => positive
  | .virtual _ => true

def MVPassage.mirror (p : MVPassage) : MVPassage :=
  match p.kind with
  | .classical positive => { p with kind := .classical (!positive) }
  | .virtual _ => { p with first := !p.first }

/-- Each crossing occurs exactly twice, on the two distinct branches with a common kind. -/
def mvPaired (word : MVWord) : Prop :=
  (word.map fun p => (p.crossing, p.first)).Nodup ∧
    ∀ p ∈ word, { p with first := !p.first } ∈ word

/-- A dart numbered 2*i is incoming at passage i and 2*i+1 is outgoing.
Cross the edge, then turn to the next dart in positive cyclic order at its endpoint. -/
def mvNextFaceDart (word : MVWord) (dart : Nat) : Nat :=
  let passage := dart / 2
  let forward := dart % 2 == 1
  let arrival := if forward then (passage + 1) % word.length
    else (passage + word.length - 1) % word.length
  let p := word[arrival]!
  let mate := word.idxOf { p with first := !p.first }
  let arrivalForward := !forward
  let outgoing := if p.first == p.orderedPositively then arrivalForward else !arrivalForward
  2 * mate + if outgoing then 1 else 0

def mvOrbitMinimum (next : Nat → Nat) : Nat → Nat → Nat
  | 0, dart => dart
  | fuel + 1, dart => min dart (mvOrbitMinimum next fuel (next dart))

/-- The number of cycles of the face permutation of a nonempty paired word. -/
def mvFaceCount (word : MVWord) : Nat :=
  let darts := 2 * word.length
  ((List.range darts).filter fun dart =>
    mvOrbitMinimum (mvNextFaceDart word) darts dart == dart).length

/-- A single oriented traversal gives a connected ribbon graph. For a nonempty word,
the sphere condition V−E+F=2 reads F=V+2 because E=2V. The empty word is a circle. -/
def mvIsDiagram (word : MVWord) : Prop :=
  mvPaired word ∧ (word = [] ∨ mvFaceCount word = word.length / 2 + 2)

/-- Each entry in the cyclic context gives a local strand and the exterior word after
it. Each strand occurs once. Crossing identifiers of the local patch are fresh. -/
def mvFill (context : List (Nat × MVWord)) (strands : List MVWord) : MVWord :=
  context.flatMap fun (strand, exterior) => strands[strand]! ++ exterior

def mvReplacement (before after : List MVWord) (left right : MVWord) : Prop :=
  ∃ context : List (Nat × MVWord),
    (context.map Prod.fst).Perm (List.range before.length) ∧
    (∀ entry ∈ context, ∀ p ∈ entry.2, ∀ q ∈ before.flatten ++ after.flatten,
      p.crossing ≠ q.crossing) ∧
    left = mvFill context before ∧ right = mvFill context after

def mvOrient (reverse : Bool) (strand : MVWord) : MVWord :=
  if reverse then strand.reverse else strand

/-- The local blocks are drawn with strands running top to bottom. At a classical
site, leftOver marks the overpass before the specified strands are reoriented. -/
inductive MVSite where
  | classical (leftOver : Bool)
  | virtual (label : Nat)

def mvSitePassages (id : Nat) (site : MVSite) (reverseLeft reverseRight : Bool) :
    MVPassage × MVPassage :=
  let opposite := reverseLeft != reverseRight
  match site with
  | .classical leftOver =>
      let positive := leftOver == opposite
      (⟨id, .classical positive, leftOver⟩, ⟨id, .classical positive, !leftOver⟩)
  | .virtual label =>
      (⟨id, .virtual label, opposite⟩, ⟨id, .virtual label, !opposite⟩)

/-- The overpassing strand in a classical bigon is the same at both sites.
A virtual bigon has a single virtual type. -/
def mvBigonSecondSite (site : MVSite) : MVSite :=
  match site with
  | .classical leftOver => .classical (!leftOver)
  | .virtual label => .virtual label

/-- The three sites are AB, AC, BC, for initial left-to-right strands A, B, C.
Classical overpasses come from a total height order. In each virtual triangle one
strand crosses both others virtually with the same type. -/
inductive MVTriangle : MVSite → MVSite → MVSite → Prop where
  | classical (ab ac bc : Bool) (heightOrder : ab = bc → ac = ab) :
      MVTriangle (.classical ab) (.classical ac) (.classical bc)
  | detourA (label : Nat) (bc : MVSite) : MVTriangle (.virtual label) (.virtual label) bc
  | detourB (label : Nat) (ac : MVSite) : MVTriangle (.virtual label) ac (.virtual label)
  | detourC (label : Nat) (ab : MVSite) : MVTriangle ab (.virtual label) (.virtual label)

def mvReflectPatch (mirror : Bool) (patch : List MVWord) : List MVWord :=
  if mirror then patch.map (List.map MVPassage.mirror) else patch

/-- Oriented local move patterns, before taking the symmetric transitive closure.
In each braid block the strand entries are in initial left-to-right order. -/
inductive MVStep : MVWord → MVWord → Prop where
  | rotate (head tail : MVWord) : MVStep (head ++ tail) (tail ++ head)
  | rename (word : MVWord) (name : Nat → Nat)
      (injective : ∀ {i j}, name i = name j → i = j) :
      MVStep word (word.map fun p => { p with crossing := name p.crossing })
  | first (p : MVPassage) {left right : MVWord}
      (patch : mvReplacement [[p, { p with first := !p.first }]] [[]] left right) :
      MVStep left right
  | second (a b : Nat) (distinct : a ≠ b) (site : MVSite) (ra rb : Bool)
      {left right : MVWord}
      (patch :
        let x := mvSitePassages a site ra rb
        let y := mvSitePassages b (mvBigonSecondSite site) rb ra
        mvReplacement [mvOrient ra [x.1, y.2], mvOrient rb [x.2, y.1]] [[], []] left right) :
      MVStep left right
  | third (a b c : Nat) (distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c)
      (ab ac bc : MVSite) (allowed : MVTriangle ab ac bc) (ra rb rc mirror : Bool)
      {left right : MVWord}
      (patch :
        let x := mvSitePassages a ab ra rb
        let y := mvSitePassages b ac ra rc
        let z := mvSitePassages c bc rb rc
        let before := [mvOrient ra [x.1, y.1], mvOrient rb [x.2, z.1], mvOrient rc [y.2, z.2]]
        let after := before.map List.reverse
        mvReplacement (mvReflectPatch mirror before) (mvReflectPatch mirror after) left right) :
      MVStep left right

/-- Equivalence through a finite sequence of planar diagrams. -/
inductive MVEquivalent : MVWord → MVWord → Prop where
  | refl {word : MVWord} (diagram : mvIsDiagram word) : MVEquivalent word word
  | move {left right : MVWord} (leftDiagram : mvIsDiagram left) (rightDiagram : mvIsDiagram right)
      (step : MVStep left right ∨ MVStep right left) : MVEquivalent left right
  | trans {left middle right : MVWord} :
      MVEquivalent left middle → MVEquivalent middle right → MVEquivalent left right

/-- The two passages along the closure of the two-strand braid in Figure 20.
An even number of virtual twists preserves the two positions before the final positive
classical crossing, which exchanges them and makes the closure one component. -/
def mvFamilyWord (n : Nat) : MVWord :=
  let twists := (List.range (2 * n)).map fun i =>
    (⟨i, .virtual (i % 2), i % 2 == 0⟩ : MVPassage)
  let classical : MVPassage := ⟨2 * n, .classical true, true⟩
  twists ++ [classical] ++
    twists.map (fun p => { p with first := !p.first }) ++ [{ classical with first := false }]

def mvTotalCrossings (word : MVWord) : Nat := word.length / 2

/-- Problem 6.6 asks whether 2n+1 is attained and is a lower bound over all diagrams
of K(n). Virtual types are natural-number labels, with 0 and 1 used in this family. -/
def wishpool_target_prop : Prop :=
  ∀ n : Nat, 0 < n →
    (∃ word, MVEquivalent
        (mvFamilyWord n) word ∧
      mvTotalCrossings word = 2 * n + 1) ∧
    (∀ word, MVEquivalent
        (mvFamilyWord n) word →
      2 * n + 1 ≤ mvTotalCrossings word)
