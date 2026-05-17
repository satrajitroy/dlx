// server/index.js

import express from "express";
import cors from "cors";

import { openapiSpec } from "./openapi.js";
import { listDLXExports, echoInput, inspectRocqModules } from "./rocq-adapter.js";

const app = express();
const port = process.env.PORT ?? 8082;

app.use(cors());
app.use(express.json({ limit: "1mb" }));

app.get("/", (_req, res) => {
  res.json({
    name: "Verified Rocq DLX API",
    openapi: "/openapi.json",
    health: "/health"
  });
});

app.get("/health", (_req, res) => {
  res.json({
    ok: true
  });
});

app.get("/openapi.json", (_req, res) => {
  res.json(openapiSpec);
});

app.get("/api/dlx/exports", (_req, res) => {
  res.json({
    exports: listDLXExports()
  });
});

app.post("/api/dlx/echo", (req, res) => {
  res.json(echoInput(req.body));
});

app.use((err, _req, res, _next) => {
  console.error(err);

  res.status(500).json({
    error: err instanceof Error ? err.message : String(err)
  });
});

app.listen(port, () => {
  console.log(`Verified Rocq DLX API running at http://localhost:${port}`);
  console.log(`OpenAPI spec available at http://localhost:${port}/openapi.json`);
});

app.get("/api/dlx/inspect", (_req, res) => {
  res.json(inspectRocqModules());
});