import Mathlib

/- Circuit definitions adapted from TrureTuring at 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5.
   Source file: D5/S3/Quantum/PureState/QutritDickePruningRefutation.lean
   The real amplitude function uses words indexed right to left. -/

abbrev QutritDickeState (n : ℕ) := (Fin n → Fin 3) → ℝ
abbrev QutritDickeOccupation := Fin 3 → ℕ

/-- Wire numbers increase from right to left. Out-of-register reads are zero. -/
def qutritDickeWire {n : ℕ} (t : Fin n → Fin 3) (r : ℕ) : Fin 3 :=
  if h : r < n then t ⟨r, h⟩ else 0

/-- An out-of-register update acts as the identity. -/
def qutritDickePut {n : ℕ} (t : Fin n → Fin 3) (r : ℕ) (a : Fin 3) : Fin n → Fin 3 :=
  if h : r < n then Function.update t ⟨r, h⟩ a else t

def qutritDickeControlsHold {n : ℕ} (controls : List (ℕ × Fin 3)) (t : Fin n → Fin 3) : Bool :=
  controls.all (fun p => decide (p.1 < n) && decide (qutritDickeWire t p.1 = p.2))

/-- Controlled exchange, acting by the inverse basis permutation. -/
def qutritDickeControlledX {n : ℕ} (target : ℕ) (controls : List (ℕ × Fin 3))
    (i j : Fin 3) (f : QutritDickeState n) : QutritDickeState n :=
  fun t => if qutritDickeControlsHold controls t then
    f (qutritDickePut t target (Equiv.swap i j (qutritDickeWire t target))) else f t

/-- The real rotation has rows `(c,-s)` and `(s,c)` in the `(i,j)` subspace. -/
noncomputable def qutritDickeControlledR {n : ℕ} (target : ℕ) (controls : List (ℕ × Fin 3))
    (i j : Fin 3) (c s : ℝ) (f : QutritDickeState n) : QutritDickeState n :=
  fun t => if qutritDickeControlsHold controls t then
    if qutritDickeWire t target = i then c * f t - s * f (qutritDickePut t target j)
    else if qutritDickeWire t target = j then s * f (qutritDickePut t target i) + c * f t
    else f t
  else f t

/-- The three elementary operations in the paper's `V` circuit, in time order. -/
noncomputable def qutritDickeV (n m l : ℕ) (i j : Fin 3)
    (f : QutritDickeState n) : QutritDickeState n :=
  let off := n - m
  let x := qutritDickeControlledX (off + l) [(off, j)] i j
  let cs := [(off + l, j)] ++
    (if 2 ≤ l then [(off + (l - 1), j)] else []) ++
    (if 0 < i.val ∧ l ≤ m - 2 then [(off + (m - 1), i)] else [])
  x (qutritDickeControlledR off cs i j (Real.sqrt ((l : ℝ) / m))
    (-Real.sqrt (1 - (l : ℝ) / m)) (x f))

noncomputable def qutritDickeI (n m l : ℕ) (f : QutritDickeState n) : QutritDickeState n :=
  qutritDickeV n m l 1 2 (qutritDickeV n m l 0 2 (qutritDickeV n m l 0 1 f))

/-- Both rotations use the common controls, including their boundary omissions. -/
noncomputable def qutritDickeII (n m l₁ l₂ : ℕ)
    (f : QutritDickeState n) : QutritDickeState n :=
  let off := n - m
  let x := qutritDickeControlledX (off + l₂) [(off, 2)] 1 2
  let y := qutritDickeControlledX (off + l₁) [(off, 1)] 0 1
  let cs := [(off + l₂, 2)] ++
    (if 2 ≤ l₂ then [(off + (l₂ - 1), 2)] else []) ++
    (if l₂ < l₁ - 1 then [(off + (l₁ - 1), 1)] else [])
  let r₁ := qutritDickeControlledR off ((off + l₁, 0) :: cs) 1 2
    (Real.sqrt ((l₂ : ℝ) / m)) (-Real.sqrt (1 - (l₂ : ℝ) / m))
  let r₂ := qutritDickeControlledR off ((off + l₁, 1) :: cs) 0 1
    (Real.sqrt (((l₁ - l₂ : ℕ) : ℝ) / (m - l₂ : ℕ)))
    (-Real.sqrt (1 - ((l₁ - l₂ : ℕ) : ℝ) / (m - l₂ : ℕ)))
  y (r₂ (y (x (r₁ (x f)))))

noncomputable def qutritDickePrunedTilde (n m : ℕ) (k : QutritDickeOccupation)
    (f : QutritDickeState n) : QutritDickeState n :=
  let kt := if k 0 = 0 then k 2 else max (k 1) (k 2)
  (List.Ico (max (kt + m - n) 1) (min kt (m - 1) + 1)).foldl
    (fun g l => qutritDickeI n m l g) f

noncomputable def qutritDickePrunedTildeTilde (n m : ℕ) (k : QutritDickeOccupation)
    (f : QutritDickeState n) : QutritDickeState n :=
  let l₁ := k 1 + k 2
  let l₂ := k 2
  (List.Ico (max (l₂ + m - n) 1) (min l₂ (m - 2) + 1)).foldl
    (fun g b => (List.Ico (max (l₁ + m - n) (b + 1)) (min l₁ (m - 1) + 1)).foldl
      (fun h a => qutritDickeII n m a b h) g) f

noncomputable def qutritDickePrunedW (n m : ℕ) (k : QutritDickeOccupation)
    (f : QutritDickeState n) : QutritDickeState n :=
  qutritDickePrunedTildeTilde n m k (qutritDickePrunedTilde n m k f)

/-- The largest register block acts first. -/
noncomputable def qutritDickePrunedU (n : ℕ) (k : QutritDickeOccupation)
    (f : QutritDickeState n) : QutritDickeState n :=
  (List.Ico 2 (n + 1)).reverse.foldl (fun g m => qutritDickePrunedW n m k g) f

def qutritDickeInitialWord (n : ℕ) (k : QutritDickeOccupation) : Fin n → Fin 3 :=
  fun w => if w.val < k 2 then 2 else if w.val < k 1 + k 2 then 1 else 0

/-- The normalized Dicke amplitudes have support on words of the given occupation. -/
noncomputable def qutritDickeAmplitude (n : ℕ) (k : QutritDickeOccupation) : QutritDickeState n :=
  fun t => if ∀ s, ((List.ofFn t : List (Fin 3)) : Multiset (Fin 3)).count s = k s
    then 1 / Real.sqrt ((n.factorial / ((k 0).factorial * (k 1).factorial *
      (k 2).factorial) : ℕ) : ℝ) else 0

/-- Nepomechie and Raveh, arXiv:2301.04989v4, (4.24)–(4.28), with the displayed gate order. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ k₀ k₁ k₂ : ℕ, k₀ + k₁ + k₂ = n →
    qutritDickePrunedU n ![k₀, k₁, k₂]
      (Pi.single (qutritDickeInitialWord n ![k₀, k₁, k₂]) (1 : ℝ)) =
      qutritDickeAmplitude n ![k₀, k₁, k₂]
