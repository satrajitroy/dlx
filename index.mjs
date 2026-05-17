import express from "express";
import cors from "cors";
import swaggerUi from "swagger-ui-express";

import * as DLX from "../_build/default/generated/DancingLinks.js";

const app = express();
app.use(cors());
app.use(express.json());

function summaryFromSolutions(problemType, problem, solutions) {
  return {
    problemType,
    primaryCount: problem.primary?.length ?? 0,
    rowCount: problem.rows?.length ?? 0,
    solutionCount: solutions.length,
    firstSolutionRows: solutions[0]?.length ?? 0,
  };
}

const openapi = {
  openapi: "3.0.3",
  info: { title: "DLX Solver API", version: "0.1.0" },
  paths: {
    "/api/solve/nqueens": {
      post: {
        operationId: "solveNQueens",
        requestBody: {
          required: true,
          content: {
            "application/json": {
              schema: { $ref: "#/components/schemas/NQueensRequest" },
            },
          },
        },
        responses: {
          200: {
            description: "Solve summary",
            content: {
              "application/json": {
                schema: { $ref: "#/components/schemas/SolveSummary" },
              },
            },
          },
        },
      },
    },
    "/api/solve/generated-assignment": {
      post: {
        operationId: "solveGeneratedAssignment",
        requestBody: {
          required: true,
          content: {
            "application/json": {
              schema: { $ref: "#/components/schemas/GeneratedAssignmentRequest" },
            },
          },
        },
        responses: {
          200: {
            description: "Solve summary",
            content: {
              "application/json": {
                schema: { $ref: "#/components/schemas/SolveSummary" },
              },
            },
          },
        },
      },
    },
  },
  components: {
    schemas: {
      NQueensRequest: {
        type: "object",
        properties: {
          n: { type: "integer", default: 4 },
          fuel: { type: "integer", default: 20 },
        },
      },
      GeneratedAssignmentRequest: {
        type: "object",
        properties: {
          nDemands: { type: "integer", default: 10 },
          nResources: { type: "integer", default: 4 },
          nSlots: { type: "integer", default: 3 },
          nCaps: { type: "integer", default: 2 },
          nReqs: { type: "integer", default: 2 },
          fuel: { type: "integer", default: 30 },
        },
      },
      SolveSummary: {
        type: "object",
        properties: {
          problemType: { type: "string" },
          primaryCount: { type: "integer" },
          rowCount: { type: "integer" },
          solutionCount: { type: "integer" },
          firstSolutionRows: { type: "integer" },
        },
      },
    },
  },
};

app.get("/openapi.json", (_, res) => res.json(openapi));
app.use("/docs", swaggerUi.serve, swaggerUi.setup(openapi));

app.post("/api/solve/nqueens", (req, res) => {
  const { n = 4, fuel = 20 } = req.body ?? {};

  const problem = DLX.CombinatoricsDLX.nqueens_problem(n);
  const solutions = DLX.ColoredDLXGeneric.solve(
    DLX.CombinatoricsDLX.combEq ?? DLX.CombinatoricsDLX.CombEq,
    fuel,
    problem
  );

  res.json(summaryFromSolutions("nQueens", problem, solutions));
});

app.post("/api/solve/generated-assignment", (req, res) => {
  const {
    nDemands = 10,
    nResources = 4,
    nSlots = 3,
    nCaps = 2,
    nReqs = 2,
    fuel = 30,
  } = req.body ?? {};

  const problem =
    DLX.GeneratedAssignmentDLX.generated_assignment_problem(
      nDemands,
      nResources,
      nSlots,
      nCaps,
      nReqs
    );

  const solutions = DLX.ColoredDLXGeneric.solve(
    DLX.AssignmentDLX.stringEq ?? DLX.AssignmentDLX.StringEq,
    fuel,
    problem
  );

  res.json(summaryFromSolutions("generatedAssignment", problem, solutions));
});

app.listen(3001, () => {
  console.log("DLX OpenAPI server:");
  console.log("  API:  http://localhost:3001/openapi.json");
  console.log("  Docs: http://localhost:3001/docs");
});