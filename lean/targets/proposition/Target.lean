import Mathlib

-- note.tex, Sections 1 and 4. Two terminals and the interior vertices of three paths.
abbrev ThetaVertex (lengths : Fin 3 → ℕ) :=
  Fin 2 ⊕ (Σ i : Fin 3, Fin (lengths i - 1))

-- note.tex, Section 4. Adjacency consists precisely of the edges along the three paths.
def thetaGraph (lengths : Fin 3 → ℕ) : SimpleGraph (ThetaVertex lengths) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | .inl u, .inl v => u = 0 ∧ v = 1 ∧ ∃ i, lengths i = 1
    | .inl u, .inr ⟨_, j⟩ => u = 0 ∧ j.val = 0
    | .inr ⟨i, j⟩, .inl v => v = 1 ∧ j.val + 1 = lengths i - 1
    | .inr ⟨i, j⟩, .inr ⟨i', j'⟩ => i = i' ∧ j.val + 1 = j'.val


-- note.tex, Sections 1 and 3. M_e = D - e A.
noncomputable def spectralMatrix {V : Type} [Fintype V]
    (G : SimpleGraph V) (e : ℝ) : Matrix V V ℝ := by
  classical
  exact G.degMatrix ℝ - e • G.adjMatrix ℝ

-- note.tex, Section 3. Algebraic eigenvalue multiplicity for the real symmetric matrices.
noncomputable def eigenMultiplicity {V : Type} [Fintype V]
    (G : SimpleGraph V) (e eigenvalue : ℝ) : ℕ := by
  classical
  exact (spectralMatrix G e).charpoly.rootMultiplicity eigenvalue

def wishpool_target_prop : Prop :=
  ∀ lengths : Fin 3 → ℕ, (∀ i, 2 ≤ lengths i) →
    ∀ e : ℝ, (e = 1 ∨ e = -1) →
      let G := thetaGraph lengths
      (∀ eigenvalue : ℝ, eigenMultiplicity G e eigenvalue ≤ 2) ∧
      (∀ k d : ℕ, 1 ≤ k → k < d → Nat.Coprime k d →
        (∃ i : Fin 3, d ∣ lengths i) →
        let t : ℝ := 2 * Real.cos (Real.pi * (k : ℝ) / (d : ℝ))
        let sign := fun i : Fin 3 => (-1 : ℝ) ^ (k * (lengths i / d))
        let twoSingular := fun i j m : Fin 3 =>
          i ≠ j ∧ i ≠ m ∧ j ≠ m ∧ d ∣ lengths i ∧ d ∣ lengths j ∧ ¬ d ∣ lengths m
        let arithmetic := fun i m : Fin 3 =>
          d ∣ (lengths m - 1) ∧
            (-1 : ℝ) ^ (k * ((lengths m - 1) / d)) = e * sign i
        let double :=
          ((∀ i : Fin 3, d ∣ lengths i) ∧ (∀ i j, sign i = sign j)) ∨
          (∃ i j m : Fin 3, twoSingular i j m ∧ sign i = sign j ∧ arithmetic i m)
        let mult := eigenMultiplicity G e (2 - e * t)
        (mult = 2 ↔ double) ∧
        (¬ double → mult ≤ 1) ∧
        ((∀ i : Fin 3, d ∣ lengths i) → (∃ i j, sign i ≠ sign j) → mult = 1) ∧
        (∀ i j m : Fin 3, twoSingular i j m →
          (sign i ≠ sign j → mult = 0) ∧
          (sign i = sign j → ¬ arithmetic i m → mult = 1)))
