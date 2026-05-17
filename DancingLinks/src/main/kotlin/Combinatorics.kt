package com.simulationmcmc.dlx

sealed class CCol {
    data class Slot(val i: Int) : CCol()
    data class Value(val i: Int) : CCol()
    data object PickOne : CCol()
    data class PartAt(val i: Int, val x: Int) : CCol()
    data class QRow(val i: Int) : CCol()
    data class QCol(val i: Int) : CCol()
    data class QDiag1(val i: Int) : CCol()
    data class QDiag2(val i: Int) : CCol()
}

object CombinatoricsDLX {
    private fun item(c: CCol): Item<CCol> = Item(c, null)

    private fun slots(k: Int) = (0 until k).map { CCol.Slot(it) }
    private fun values(n: Int) = (0 until n).map { CCol.Value(it) }

    private fun tupleRow(slot: Int, value: Int): Row<CCol> =
        listOf(item(CCol.Slot(slot)), item(CCol.Value(value)))

    private fun assignmentRows(k: Int, n: Int): List<Row<CCol>> =
        (0 until k).flatMap { s ->
            (0 until n).map { v -> tupleRow(s, v) }
        }

    fun tupleProblem(k: Int, n: Int): Problem<CCol> =
        Problem(primary = slots(k), rows = assignmentRows(k, n))

    fun permutationProblem(k: Int, n: Int): Problem<CCol> =
        Problem(primary = slots(k), secondary = values(n), rows = assignmentRows(k, n))

    fun combinations(k: Int, n: Int, start: Int = 0): List<List<Int>> {
        if (k == 0) return listOf(emptyList())
        return (start until n).flatMap { v ->
            combinations(k - 1, n, v + 1).map { rest -> listOf(v) + rest }
        }
    }

    private fun combinationRow(xs: List<Int>): Row<CCol> =
        listOf(item(CCol.PickOne)) +
                xs.flatMapIndexed { slot, x ->
                    listOf(item(CCol.Slot(slot)), item(CCol.Value(x)))
                }

    fun combinationProblem(k: Int, n: Int): Problem<CCol> =
        Problem(primary = listOf(CCol.PickOne), rows = combinations(k, n).map(::combinationRow))

    fun sumNat(xs: List<Int>) = xs.sum()

    fun nonIncreasing(xs: List<Int>): Boolean =
        xs.zipWithNext().all { (a, b) -> b <= a }

    fun isPartitionOf(n: Int, xs: List<Int>): Boolean =
        xs.sum() == n && nonIncreasing(xs)

    fun partitionsBounded(n: Int, maxPart: Int = n): List<List<Int>> {
        if (n == 0) return listOf(emptyList())
        return (1..maxPart).flatMap { x ->
            if (x > n) emptyList()
            else partitionsBounded(n - x, x).map { rest -> listOf(x) + rest }
        }
    }

    fun partitionsOf(n: Int): List<List<Int>> =
        partitionsBounded(n).filter { isPartitionOf(n, it) }

    private fun partitionRow(xs: List<Int>): Row<CCol> =
        listOf(item(CCol.PickOne)) +
                xs.mapIndexed { i, x -> item(CCol.PartAt(i, x)) }

    fun partitionProblem(n: Int): Problem<CCol> =
        Problem(primary = listOf(CCol.PickOne), rows = partitionsOf(n).map(::partitionRow))

    private fun diag1(r: Int, c: Int) = r + c
    private fun diag2(n: Int, r: Int, c: Int) = r + (n - 1 - c)

    private fun queenRow(n: Int, r: Int, c: Int): Row<CCol> =
        listOf(
            item(CCol.QRow(r)),
            item(CCol.QCol(c)),
            item(CCol.QDiag1(diag1(r, c))),
            item(CCol.QDiag2(diag2(n, r, c)))
        )

    private fun queenRows(n: Int): List<Row<CCol>> =
        (0 until n).flatMap { r ->
            (0 until n).map { c -> queenRow(n, r, c) }
        }

    fun nQueensProblem(n: Int): Problem<CCol> =
        Problem(
            primary = (0 until n).map { CCol.QRow(it) } +
                    (0 until n).map { CCol.QCol(it) },
            secondary = (0 until (2 * n - 1)).map { CCol.QDiag1(it) } +
                    (0 until (2 * n - 1)).map { CCol.QDiag2(it) },
            rows = queenRows(n)
        )
}

fun main() {
    val solver = ColoredDLX<CCol>()

    println(solver.solve(CombinatoricsDLX.tupleProblem(3, 4), 10).size)
    println(solver.solve(CombinatoricsDLX.permutationProblem(3, 4), 10).size)
    println(solver.solve(CombinatoricsDLX.nQueensProblem(4), 10).size)
}