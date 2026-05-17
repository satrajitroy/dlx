package com.simulationmcmc.dlx

class ColoredDLX<C>(
    private val eq: (C, C) -> Boolean = { a, b -> a == b }
) {
    private fun rowHasCol(c: C, row: Row<C>): Boolean =
        row.any { eq(it.col, c) }

    private fun colorForCol(c: C, row: Row<C>): C? =
        row.firstOrNull { eq(it.col, c) }?.color

    private fun colorsCompatible(a: C?, b: C?): Boolean =
        a == null || b == null || eq(a, b)

    private fun conflictOnCol(c: C, chosen: Row<C>, candidate: Row<C>): Boolean =
        rowHasCol(c, candidate) &&
            !colorsCompatible(colorForCol(c, chosen), colorForCol(c, candidate))

    private fun conflictsWith(chosen: Row<C>, candidate: Row<C>): Boolean =
        chosen.any { item ->
            rowHasCol(item.col, candidate) &&
                if (item.color == null) true
                else conflictOnCol(item.col, chosen, candidate)
        }

    private fun removeConflictingRows(chosen: Row<C>, rows: List<Row<C>>): List<Row<C>> =
        rows.filterNot { conflictsWith(chosen, it) }

    private fun removePrimaryCoveredBy(row: Row<C>, primary: List<C>): List<C> =
        primary.filterNot { rowHasCol(it, row) }

    private fun bestColumn(primary: List<C>, rows: List<Row<C>>): C? =
        primary.minByOrNull { c -> rows.count { rowHasCol(c, it) } }

    fun solve(problem: Problem<C>, fuel: Int = problem.primary.size + 1): List<List<Row<C>>> =
        search(
            fuel = fuel,
            primary = problem.primary,
            rows = problem.rows,
            chosen = emptyList()
        )

    private fun search(
        fuel: Int,
        primary: List<C>,
        rows: List<Row<C>>,
        chosen: List<Row<C>>
    ): List<List<Row<C>>> {
        if (fuel <= 0) return emptyList()
        if (primary.isEmpty()) return listOf(chosen.reversed())

        val c = bestColumn(primary, rows) ?: return emptyList()
        val candidates = rows.filter { rowHasCol(c, it) }

        return candidates.flatMap { row ->
            val nextPrimary = removePrimaryCoveredBy(row, primary)
            val nextRows = removeConflictingRows(row, rows)
            search(
                fuel = fuel - 1,
                primary = nextPrimary,
                rows = nextRows,
                chosen = listOf(row) + chosen
            )
        }
    }
}

fun item(col: String, color: String? = null) = Item(col, color)

val problem = Problem(
    primary = listOf("Pencil", "Paper", "Glue"),
    secondary = listOf("Michaels", "Walmart", "Target"),
    rows = listOf(
        listOf(item("Pencil"), item("Glue"), item("Michaels", "East")),
        listOf(item("Paper"), item("Glue"), item("Walmart", "West")),
        listOf(item("Pencil"), item("Target", "West")),
        listOf(item("Paper"), item("Michaels", "East"))
    )
)

val solver = ColoredDLX<String>()
val solutions = solver.solve(problem, fuel = 20)

fun main() { println(solutions) }