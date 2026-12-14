import Mathlib

open SimpleGraph
open scoped Sym2

def deleteVertices {n : ℕ} (G : SimpleGraph (Fin n)) (removed : Finset (Fin n)) :
    SimpleGraph {v : Fin n // v ∉ removed} :=
  G.induce {v | v ∉ removed}

def wishpool_target_prop : Prop :=
  ∀ (p n : ℕ) (F : SimpleGraph (Fin p)) (u a : Fin p) (root gone : Fin n)
    (different : root ≠ gone), F.Connected → u ≠ a → 4 ≤ n → Even n →
    let C := cycleGraph n
    let deleted := deleteVertices C {gone}
    let stays : {j : Fin n // j ∉ ({gone} : Finset (Fin n))} := ⟨root,by simpa using different⟩
    let before : ℤ := ∑ j : Fin n, ((F.dist u a + C.dist root j : ℕ) : ℤ)
    let after : ℤ := ∑ j : {j : Fin n // j ∉ ({gone} : Finset (Fin n))},
      ((F.dist u a + deleted.dist stays j : ℕ) : ℤ)
    let sn : ℤ := ∑ j : Fin n, (C.dist root j : ℤ)
    let snew : ℤ := ∑ j : {j : Fin n // j ∉ ({gone} : Finset (Fin n))},
      (deleted.dist stays j : ℤ)
    after = before ↔ snew - sn = (F.dist u a : ℤ)
